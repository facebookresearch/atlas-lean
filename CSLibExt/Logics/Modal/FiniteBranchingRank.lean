/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin

/-!
# Natural ranks for well-founded finitely branching Kripke frames

If outgoing edges are well-founded and each world has finitely many successors,
a natural rank can be assigned recursively by taking the maximum successor rank
plus one, with rank zero at terminal worlds. This is the least strictly decreasing
rank and does not require a uniform bound across worlds. Conversely, a strictly
decreasing natural rank implies well-foundedness even without finite branching.
-/

@[expose] public section

namespace Cslib.Modal.KripkeModel

variable {W A : Type*} (M : KripkeModel W A)

/-- Recurse along outgoing edges, assigning the finite supremum of successor ranks plus one. -/
noncomputable def finiteBranchRank (terminating : WellFounded fun y x => M.rel x y)
    (branching : ∀ x, Fintype {y // M.rel x y}) : W → ℕ :=
  terminating.fix fun x recur =>
    (@Finset.univ {y // M.rel x y} (branching x)).sup fun y => recur y.1 y.2 + 1

/-- Unfold the rank at a world using just the ranks at its immediate successors. -/
theorem finiteBranchRank_eq (terminating : WellFounded fun y x => M.rel x y)
    (branching : ∀ x, Fintype {y // M.rel x y}) (x : W) :
    M.finiteBranchRank terminating branching x =
      (@Finset.univ {y // M.rel x y} (branching x)).sup
        (fun y => M.finiteBranchRank terminating branching y.1 + 1) := by
  conv_lhs => rw [finiteBranchRank, WellFounded.fix_eq]
  rfl

/-- A terminal world has rank zero. -/
theorem finiteBranchRank_eq_zero_of_terminal (terminating : WellFounded fun y x => M.rel x y)
    (branching : ∀ x, Fintype {y // M.rel x y}) {x : W} (terminal : ∀ y, ¬ M.rel x y) :
    M.finiteBranchRank terminating branching x = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [M.finiteBranchRank_eq terminating branching x]
  exact Finset.sup_le fun y _ => False.elim (terminal y.1 y.2)

/-- The recursive rank is strictly decreasing in the outgoing direction. -/
theorem finiteBranchRank_decreases (terminating : WellFounded fun y x => M.rel x y)
    (branching : ∀ x, Fintype {y // M.rel x y}) {x y : W} (edge : M.rel x y) :
    M.finiteBranchRank terminating branching y < M.finiteBranchRank terminating branching x := by
  rw [M.finiteBranchRank_eq terminating branching x]
  have member : (⟨y, edge⟩ : {z // M.rel x z}) ∈
      @Finset.univ {z // M.rel x z} (branching x) := @Finset.mem_univ _ (branching x) _
  exact Finset.le_sup (f := fun z => M.finiteBranchRank terminating branching z.1 + 1) member

/-- Any other decreasing natural rank bounds the recursive rank pointwise. -/
theorem finiteBranchRank_le (terminating : WellFounded fun y x => M.rel x y)
    (branching : ∀ x, Fintype {y // M.rel x y}) (rank : W → ℕ)
    (decreases : ∀ ⦃x y⦄, M.rel x y → rank y < rank x) (x : W) :
    M.finiteBranchRank terminating branching x ≤ rank x := by
  refine terminating.induction (C := fun z => M.finiteBranchRank terminating branching z ≤ rank z)
    x ?_
  intro z ih
  rw [M.finiteBranchRank_eq terminating branching z]
  refine Finset.sup_le fun y _ => ?_
  exact Nat.le_trans (Nat.succ_le_succ (ih y.1 y.2)) (decreases y.2)

/-- A decreasing natural rank implies well-foundedness, regardless of branching. -/
theorem wellFounded_of_decreasing_natRank (rank : W → ℕ)
    (decreases : ∀ ⦃x y⦄, M.rel x y → rank y < rank x) :
    WellFounded (fun y x => M.rel x y) := by
  have sub : Subrelation (fun y x => M.rel x y) (fun y x => rank y < rank x) :=
    fun edge => decreases edge
  exact Subrelation.wf sub (measure rank).wf

/-- With finite branching, well-foundedness and existence of a decreasing natural rank
are equivalent. Neither condition imposes a uniform upper bound on the rank. -/
theorem wellFounded_iff_exists_natRank (branching : ∀ x, Finite {y // M.rel x y}) :
    WellFounded (fun y x => M.rel x y) ↔
      ∃ rank : W → ℕ, ∀ ⦃x y⦄, M.rel x y → rank y < rank x := by
  constructor
  · intro terminating
    let instances (x : W) := @Fintype.ofFinite _ (branching x)
    exact ⟨M.finiteBranchRank terminating instances,
      fun _ _ edge => M.finiteBranchRank_decreases terminating instances edge⟩
  · rintro ⟨rank, decreases⟩
    exact M.wellFounded_of_decreasing_natRank rank decreases

end Cslib.Modal.KripkeModel
