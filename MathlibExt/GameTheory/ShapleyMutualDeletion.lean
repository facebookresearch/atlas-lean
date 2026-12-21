/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValueAxioms
import Mathlib.Tactic

/-! # Bilateral and group deletion effects on unanimity dividends -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ShapleyMutualDeletion

open Finset MathlibExt.GameTheory.ShapleyValue

/-- **Dividend game after deletions.** A finite family of nonempty required teams $T_k$
earns real dividends $c_k$ when all team members are present. A deleted set $D$ is kept in
the population as dummy players: every dividend requiring a member of $D$ becomes unavailable.
This convention compares allocations on the same set of player labels before and after a
deletion. It is not a merger of player identities.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.1, p. 206, defines the veto game.
Removing dividends that require a deleted participant is the construction used here. -/
def retained {I K : Type*} [DecidableEq I] [Fintype K] (T : K → Finset I) (c : K → ℝ)
    (D : Finset I) : CoopGame I := ∑ k, if Disjoint D (T k) then c k • unanimity (T k) else 0

/-- **Lost credit is the share of the destroyed dividends.** For finite player and dividend sets,
with every team $T_k$ nonempty, the difference between player $i$'s original Shapley value and its
value after deleting $D$ equals the sum of $c_k/|T_k|$ over teams containing $i$ and meeting $D$. No
sign condition on the dividends is needed. In particular deleting $j$ changes $i$'s Shapley value by
exactly as much as deleting $i$ changes $j$'s, including the case of identical labels.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.1, p. 206, and Theorem 12.3.5,
p. 208, give the veto model and Shapley formula. The deletion accounting and symmetry are local. -/
theorem mutual_loss {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] (T : K → Finset I)
    (c : K → ℝ) (ne : ∀ k, (T k).Nonempty) :
    let loss := fun (i : I) (D : Finset I) =>
      shapleyFormula (retained T c ∅) i - shapleyFormula (retained T c D) i
    (∀ i D, loss i D = ∑ k, if i ∈ T k ∧ ¬ Disjoint D (T k) then c k / (T k).card else 0) ∧
      ∀ i j, loss i {j} = loss j {i} := by
  intro loss
  have val (i : I) (D : Finset I) : shapleyFormula (retained T c D) i =
      ∑ k, if Disjoint D (T k) ∧ i ∈ T k then c k / (T k).card else 0 := by
    unfold retained; rw [map_sum]; simp only [Finset.sum_apply]; apply sum_congr rfl; intro k _
    by_cases hd : Disjoint D (T k)
    · simp [hd, shapleyFormula_unanimity (ne k), mul_ite, div_eq_mul_inv]
    · simp [hd]
  have formula (i : I) (D : Finset I) : loss i D =
      ∑ k, if i ∈ T k ∧ ¬ Disjoint D (T k) then c k / (T k).card else 0 := by
    dsimp only [loss]; rw [val, val,← sum_sub_distrib]; apply sum_congr rfl; intro k _
    by_cases hi : i ∈ T k <;> by_cases hd : Disjoint D (T k) <;> simp [hi, hd]
  refine ⟨formula, ?_⟩; intro i j; rw [formula, formula]; simp [and_comm]

/-- **How much adding individual deletion effects overcounts a group.** Let every team $T_k$ be
nonempty. With player $i$ fixed, consider removing each member of a group separately and summing the
resulting changes in $i$'s Shapley credit. Subtract the effect of deleting the group all at once. A
dividend requiring $i$ and $h$ group members contributes its per-member share times $\max(0,h-1)$ to
that difference. In particular, no overlap correction is needed for teams meeting the deleted group
in at most one member. Zero and signed dividends are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, concerns the Shapley
allocation. The multiplicity correction for deleting a group is derived here. -/
theorem overlap {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] (T : K → Finset I)
    (c : K → ℝ) (ne : ∀ k, (T k).Nonempty) (i : I) (D : Finset I) :
    let loss := fun S => shapleyFormula (retained T c ∅) i - shapleyFormula (retained T c S) i
    (∑ j ∈ D, loss {j}) - loss D = ∑ k, if i ∈ T k then
      (((D ∩ T k).card - 1 : ℕ) : ℝ) * (c k / (T k).card) else 0 := by
  intro loss; have f := (mutual_loss T c ne).1 i; change (∑ j ∈ D, _) - _ = _
  dsimp only [loss]; simp_rw [f]; rw [sum_comm,← sum_sub_distrib]; apply sum_congr rfl; intro k _
  by_cases hi : i ∈ T k
  · simp only [hi, true_and, disjoint_singleton_left, not_not, ite_true]
    rw [← sum_filter, sum_const]; have eq : D.filter (fun j => j ∈ T k) = D ∩ T k := by ext; simp
    rw [eq, nsmul_eq_mul]; by_cases hd : Disjoint D (T k)
    · simp [hd, Finset.disjoint_iff_inter_eq_empty.mp hd]
    · have nn : 1 ≤ (D ∩ T k).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
      rw [ite_eq_left hd, Nat.cast_sub nn]; push_cast; ring
  · simp [hi]

end MathlibExt.GameTheory.ShapleyMutualDeletion
