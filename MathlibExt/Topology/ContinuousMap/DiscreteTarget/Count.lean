/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.DiscreteTarget.Components
import Mathlib.Tactic

/-!
# Counting maps to finite discrete spaces
-/

public noncomputable section
open Set Function Topology TopologicalSpace Filter
namespace ContinuousMap.DiscreteTarget

variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]

def inject_binary [Nontrivial D] : C(X, Fin 2) ↪ C(X, D) := by
  apply Classical.choice; obtain ⟨u,v,ne⟩ := exists_pair_ne D
  let c : Fin 2 → D := ![u,v]
  have inj : Injective c := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [c]
  exact ⟨⟨fun f => ⟨c ∘ f,continuous_of_discreteTopology.comp f.continuous⟩,
    fun f g h => ContinuousMap.ext fun x => inj (congrArg (fun q : C(X, D) => q x) h)⟩⟩

omit [DiscreteTopology D] in
lemma infinite_maps [Nontrivial D] [Infinite (ConnectedComponents X)] : Infinite C(X, D) := by
  have := infinite_clopens (X := X)
  let e := (clopens_binary X).symm.toEmbedding.trans (inject_binary (D := D))
  exact Infinite.of_injective e e.injective

/-- **A finite discrete target with at least two values detects finiteness of components.**
For a nontrivial finite discrete target the set of continuous maps is finite exactly when
the source has finitely many connected components. With $n$ finite components and $k$ target
points, there are exactly $k^n$ maps. No local connectedness assumption is needed.

Source: Derived in connection with the counting problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.6x, printed p. 135. -/
theorem count_maps [Nontrivial D] [Finite D] :
    (Finite C(X, D) ↔ Finite (ConnectedComponents X)) ∧
      (Finite (ConnectedComponents X) →
        Nat.card C(X, D) = Nat.card D ^ Nat.card (ConnectedComponents X)) := by
  constructor
  · constructor
    · intro h; by_contra! inf; have := infinite_maps (X := X) (D := D); exact not_finite C(X, D)
    · intro h; exact Finite.of_equiv _ (colorChart X D).symm
  · intro h; rw [Nat.card_congr (colorChart X D),Nat.card_fun]

/-- **Exactly two connected components give exactly the square of the number of colors.**
Let $k\ge2$. For an arbitrary space and a discrete set of $k$ colors, the set of continuous
colorings has exactly $k^2$ elements if and only if the space has exactly two connected
components. In particular an infinite set of components is not counted as a finite one.

Source: The question of when there are exactly $k^2$ maps is posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.6x, printed p. 135. The criterion is derived here. -/
theorem square_iff [Finite D] (hk : 2 ≤ Nat.card D) :
    Nat.card C(X, D) = Nat.card D ^ 2 ↔ Nat.card (ConnectedComponents X) = 2 := by
  have : Nontrivial D := by
    cases subsingleton_or_nontrivial D with
    | inl h => let _ := Fintype.ofFinite D
               have le := Fintype.card_le_one_iff_subsingleton.mpr h
               rw [Nat.card_eq_fintype_card] at hk; omega
    | inr h => exact h
  cases finite_or_infinite (ConnectedComponents X) with
  | inl h => rw [(count_maps (X := X) (D := D)).2 h]; exact (Nat.pow_right_injective hk).eq_iff
  | inr h => have := infinite_maps (X := X) (D := D)
             have nz : Nat.card D ^ 2 ≠ 0 := pow_ne_zero _ (by omega)
             simp [Nat.card_eq_zero_of_infinite, Ne.symm nz]

/-- **The zero-color and one-color cases do not require two connected components.**
With one available color every space has exactly one continuous coloring. With no colors
the set of colorings is empty exactly when the source is nonempty; the empty source has one
empty coloring. Thus the empty-target count uses actual emptiness, not a convention for
cardinalities of infinite types.

Source: The question of when there are exactly $k^2$ maps is posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.6x, printed p. 135. The criterion is derived here. -/
theorem small_targets (X : Type*) [TopologicalSpace X] :
    Nonempty (Unique C(X, Fin 1)) ∧ (IsEmpty C(X, Fin 0) ↔ Nonempty X) ∧
    (IsEmpty X → Nonempty (Unique C(X, Fin 0))) := by
  classical
  have emptyMap [IsEmpty X] : C(X, Fin 0) := ⟨isEmptyElim,continuous_of_discreteTopology⟩
  refine ⟨⟨{ default := ContinuousMap.const X 0, uniq := fun _ => Subsingleton.elim .. }⟩,?_,?_⟩
  · exact ⟨fun h => by by_contra! nx; exact h.false emptyMap,
      fun h => ⟨fun f => Fin.elim0 (f h.some)⟩⟩
  · intro _; exact ⟨{ default := emptyMap, uniq := fun _ => Subsingleton.elim .. }⟩

lemma palette_test (X : Type*) [TopologicalSpace X] (k : ℕ) :
    ENat.card C(X, Fin k) = ((k^2 : ℕ) : ℕ∞) ↔
      (k = 0 ∧ Nonempty X) ∨ k = 1 ∨ (2 ≤ k ∧ Nat.card (ConnectedComponents X) = 2) := by
  rcases k with _ | k
  · simpa [ENat.card_eq_zero_iff_empty] using (small_targets X).2.1
  rcases k with _ | k
  · simpa using (ENat.card_eq_one_iff_unique.mpr (small_targets X).1)
  · have h : 2 ≤ Nat.card (Fin (k+2)) := by simp
    have e := square_iff (X := X) (D := Fin (k+2)) h
    simp only [Nat.card_fin] at e
    have nz : 0 < (k+2)^2 := by positivity
    have criterion : ENat.card C(X, Fin (k+2)) = (( (k+2)^2 : ℕ) : ℕ∞) ↔
        Nat.card C(X, Fin (k+2)) = (k+2)^2 := by
      cases finite_or_infinite C(X, Fin (k+2)) with
      | inl fin => let _ := Fintype.ofFinite C(X, Fin (k+2))
                   rw [ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card]; exact Nat.cast_inj
      | inr inf => rw [ENat.card_eq_top_of_infinite, Nat.card_eq_zero_of_infinite]
                   exact iff_of_false (ENat.top_ne_natCast _) (Ne.symm nz.ne')
    refine (criterion.trans e).trans ?_
    omega

end ContinuousMap.DiscreteTarget
