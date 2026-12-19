/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValueAxioms
import Mathlib.Tactic

/-! # Capacity increments of capped participation layers -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CapacityLayerShapley

open Finset MathlibExt.GameTheory.ShapleyValue

/-- **Eligible participants in a coalition.** For an eligible group $T$ and a coalition $S$,
these are the members of $T$ that belong to $S$. The group, but not the ambient player type,
is required to be finite.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, uses coalition values.
This layer notation is defined here. -/
def active {I : Type*} (T : Finset I) (S : Set I) : Finset I := by
  classical exact T.filter (· ∈ S)

/-- **Eligibility and participation.** A player belongs to the active set for a finite
eligible group and an arbitrary coalition exactly when it belongs to both.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, uses coalition values.
This membership equivalence is proved here. -/
theorem mem_active {I : Type*} (T : Finset I) (S : Set I) (i : I) :
    i ∈ active T S ↔ i ∈ T ∧ i ∈ S := by classical exact mem_filter

/-- **Capped participation layer.** For a finite set of eligible users $T$, the coalition
$S$ earns the smaller of the capacity $k$ and the number of users in $S∩T$. Capacity zero
yields the zero game; capacity one yields an activation layer. The grand value is not
required to be normalized to one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, characterizes the Shapley
allocation. This capped layer is defined here. -/
def layer {I : Type*} (T : Finset I) (k : ℕ) : CoopGame I := by
  classical
  refine ⟨fun S => (min k (active T S).card : ℕ), ?_⟩
  have e : active T (∅ : Set I) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro j hj
    exact ((mem_active T (∅ : Set I) j).mp hj).2
  rw [e, card_empty, Nat.min_zero, Nat.cast_zero]

/-- **Shapley charge of a capacity-limited layer.** In a finite population with nonempty
eligible group $T$, an eligible member receives $\min(k,|T|)/|T|$ in the layer of capacity
$k$. Every other player receives zero. Capacities greater than the group size have the same
effect as a capacity equal to its size.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, gives the Shapley
characterization. The capacity-dependent allocation is proved here. -/
theorem charge {I : Type*} [Fintype I] [DecidableEq I] (T : Finset I) (ne : T.Nonempty)
    (k : ℕ) (i : I) : shapleyFormula (layer T k) i =
      if i ∈ T then (min k T.card : ℕ) / (T.card : ℝ) else 0 := by
  classical
  have outside (a : I) (ha : a ∉ T) : shapleyFormula (layer T k) a=0 := by
    apply shapleyFormula_satisfiesNullPlayerAxiom; intro S _; dsimp only [layer]
    have eq : active T (insert a S) = active T S := by
      ext j; simp only [mem_active, Set.mem_insert_iff]; grind
    exact congrArg (fun U : Finset I => ((min k U.card : ℕ) : ℝ)) eq
  have grow (a : I) (S : Set I) (aa : a ∈ T) (absent : a ∉ S) :
      (active T (insert a S)).card = (active T S).card + 1 := by
    have eq : active T (insert a S) = insert a (active T S) := by
      ext j; simp only [mem_active, mem_insert, Set.mem_insert_iff]; grind
    rw [eq, card_insert_of_notMem (by simp [mem_active, absent])]
  have same (a b : I) (aa : a ∈ T) (bb : b ∈ T) :
      shapleyFormula (layer T k) a = shapleyFormula (layer T k) b := by
    apply shapleyFormula_eq_of_areInterchangeable; intro S ha hb; dsimp only [layer]
    exact congrArg (fun m : ℕ => ((min k m : ℕ) : ℝ) - ((min k (active T S).card : ℕ) : ℝ))
      ((grow a S aa ha).trans (grow b S bb hb).symm)
  by_cases mem : i ∈ T
  · rw [ite_eq_left mem]; apply (eq_div_iff (Nat.cast_ne_zero.mpr ne.card_pos.ne')).2
    have eff := shapleyFormula_isEfficient (layer T k)
    have eq (j : I) : shapleyFormula (layer T k) j =
        if j ∈ T then shapleyFormula (layer T k) i else 0 := by
      by_cases h : j ∈ T
      · rw [ite_eq_left h]; exact same j i h mem
      · rw [ite_eq_right h]; exact outside _ h
    conv at eff => lhs; arg 2; intro j; rw [eq j]
    have all : active T Set.univ = T := by ext j; simp [mem_active]
    rw [← sum_filter] at eff; simpa [layer, all, mul_comm] using eff
  · rw [ite_eq_right mem]; exact outside i mem

/-- **Successive capacity increments recover user-group sizes.** Take finitely many nonempty
eligible sets $T_j$, with real layer dividends $c_j$. Let $F(k)$ be the Shapley allocation
to a fixed $i$ at common capacity $k$. Its forward difference $F(k+1)-F(k)$ is the sum of
$c_j/|T_j|$ over groups containing $i$ with size strictly greater than $k$. The drop from
this increment to the next is the same sum over groups of size exactly $k+1$. In particular
nonnegative dividends give decreasing increments. Neither nesting nor disjointness is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5 and Remark 12.3.6, p. 208, state
the Shapley marginal allocation. The capacity differences and recovery identity are proved here. -/
theorem curvature {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] (T : K → Finset I)
    (c : K → ℝ) (ne : ∀ j, (T j).Nonempty) (i : I) (k : ℕ) :
    let F := fun n => shapleyFormula (∑ j, c j • layer (T j) n) i
    let inc := fun n => F (n + 1) - F n
    inc k = (∑ j, if i ∈ T j ∧ k < (T j).card then c j / (T j).card else 0) ∧
      inc k - inc (k + 1) = ∑ j, if i ∈ T j ∧ (T j).card=k + 1 then c j / (T j).card else 0 := by
  intro F inc
  have val (n) : F n =
      ∑ j, if i ∈ T j then c j * ((min n (T j).card : ℕ) : ℝ) / (T j).card else 0 := by
    dsimp [F]; rw [map_sum]
    simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    apply sum_congr rfl; intro j _; rw [charge (T j) (ne j)]; split_ifs <;> ring
  have diff (n) : inc n = ∑ j, if i ∈ T j ∧ n < (T j).card then c j / (T j).card else 0 := by
    dsimp only [inc]; rw [val, val,← sum_sub_distrib]; apply sum_congr rfl; intro j _
    by_cases mem : i ∈ T j <;> by_cases big : n < (T j).card
    · simp [mem, big, min_eq_left big.le]; ring
    · simp [mem, big, min_eq_right (le_of_not_gt big), min_eq_right (by omega : (T j).card ≤ n + 1)]
    all_goals simp [mem]
  refine ⟨diff k, ?_⟩; rw [diff, diff,← sum_sub_distrib]; apply sum_congr rfl; intro j _
  by_cases mem : i ∈ T j <;> simp only [mem, true_and, false_and, ite_false, sub_zero]
  split_ifs <;> first | omega | ring

end MathlibExt.GameTheory.CapacityLayerShapley
