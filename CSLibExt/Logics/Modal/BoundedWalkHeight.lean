/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Data.Nat.Find

/-!
# Bounded walk height on Kripke frames

If some walk length is absent from a world, the world has a longest finite walk.
When this holds at every world, these lengths give the smallest natural-valued
rank strictly decreasing along every edge. A uniform rank bound below `N` is
equivalent to the absence of walks of length `N` anywhere in the frame.
-/

@[expose] public section

namespace Cslib.Modal.KripkeModel

variable {W A : Type*} (M : KripkeModel W A)

/-- There is a walk of exactly the given number of edges starting at the world. -/
def HasWalkLength : ℕ → W → Prop
  | 0, _ => True
  | n + 1, x => ∃ y, M.rel x y ∧ HasWalkLength n y

/-- Every shorter length is realized by an initial segment of a longer walk. -/
theorem hasWalkLength_of_le {m n : ℕ} {x : W} (h : m ≤ n) (walk : M.HasWalkLength n x) :
    M.HasWalkLength m x := by
  induction m generalizing n x with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨y, edge, rest⟩ := walk
      exact ⟨y, edge, ih (Nat.le_of_succ_le_succ h) rest⟩

/-- The longest walk from a world, defined by the first absent length. The bound
may depend on the world; there need not be a uniform bound on the frame. -/
noncomputable def walkHeight (bounded : ∀ x, ∃ n, ¬ M.HasWalkLength n x) (x : W) : ℕ := by
  classical
  exact Nat.find (bounded x) - 1

/-- All lengths up to the height occur, and all greater lengths are absent. -/
theorem hasWalkLength_iff_le_walkHeight (bounded : ∀ x, ∃ n, ¬ M.HasWalkLength n x)
    (n : ℕ) (x : W) : M.HasWalkLength n x ↔ n ≤ M.walkHeight bounded x := by
  classical
  have missing := Nat.find_spec (bounded x)
  have positive : 0 < Nat.find (bounded x) := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero] at missing
    exact missing trivial
  unfold walkHeight
  constructor
  · intro walk
    have before : n < Nat.find (bounded x) := by
      by_contra h
      exact missing (M.hasWalkLength_of_le (Nat.le_of_not_gt h) walk)
    omega
  · intro before
    by_contra absent
    have first := Nat.find_min' (bounded x) absent
    omega

/-- Prepending an edge to a longest walk establishes strict rank decrease. -/
theorem walkHeight_lt_of_rel (bounded : ∀ x, ∃ n, ¬ M.HasWalkLength n x)
    {x y : W} (edge : M.rel x y) : M.walkHeight bounded y < M.walkHeight bounded x := by
  have longest : M.HasWalkLength (M.walkHeight bounded y) y :=
    (M.hasWalkLength_iff_le_walkHeight bounded _ _).mpr le_rfl
  have longer : M.HasWalkLength (M.walkHeight bounded y + 1) x := ⟨y, edge, longest⟩
  exact (M.hasWalkLength_iff_le_walkHeight bounded _ _).mp longer

/-- Any natural rank strictly decreasing along edges bounds every realized length. -/
theorem hasWalkLength_le_rank (rank : W → ℕ) (decreases : ∀ ⦃x y⦄, M.rel x y → rank y < rank x)
    {n : ℕ} {x : W} (walk : M.HasWalkLength n x) : n ≤ rank x := by
  induction n generalizing x with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨y, edge, rest⟩ := walk
    have shorter : n ≤ rank y := ih rest
    have smaller : rank y < rank x := decreases edge
    omega

/-- The height is pointwise minimal among all natural ranks decreasing along edges. -/
theorem walkHeight_le_rank (bounded : ∀ x, ∃ n, ¬ M.HasWalkLength n x)
    (rank : W → ℕ) (decreases : ∀ ⦃x y⦄, M.rel x y → rank y < rank x) (x : W) :
    M.walkHeight bounded x ≤ rank x :=
  M.hasWalkLength_le_rank rank decreases
    ((M.hasWalkLength_iff_le_walkHeight bounded _ _).mpr le_rfl)

/-- A rank taking values below `N` exists exactly when there are no walks of length `N`. -/
theorem exists_boundedRank_iff_noWalk (N : ℕ) :
    (∃ rank : W → ℕ, (∀ x, rank x < N) ∧ ∀ ⦃x y⦄, M.rel x y → rank y < rank x) ↔
      ∀ x, ¬ M.HasWalkLength N x := by
  constructor
  · rintro ⟨rank, below, decreases⟩ x walk
    exact (Nat.not_le_of_gt (below x)) (M.hasWalkLength_le_rank rank decreases walk)
  · intro noWalk
    let bounded (x : W) : ∃ n, ¬ M.HasWalkLength n x := ⟨N, noWalk x⟩
    refine ⟨M.walkHeight bounded, ?_, ?_⟩
    · intro x
      exact Nat.lt_of_not_ge fun tooHigh =>
        noWalk x ((M.hasWalkLength_iff_le_walkHeight bounded N x).mpr tooHigh)
    · intro x y edge
      exact M.walkHeight_lt_of_rel bounded edge

end Cslib.Modal.KripkeModel
