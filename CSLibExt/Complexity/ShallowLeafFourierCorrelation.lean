/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.Certificate
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

open BooleanCube

/-- **Real labels for a decision tree.** Give each leaf a real number, independently of the
numbers assigned to other leaves. An internal node carries both subtrees’ labelings.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Definition 3.13, p. 73, permits real labels in a decision tree with no
repeated path query. Exercise 3.30, p. 89, asks about a specified leaf label. The separate
recursive labeling is defined here. -/
def RealLeafLabels {E : Type*} : StatMech.OSSS.DecisionTree E → Type
  | .leaf _ => ℝ
  | .node _ t u => RealLeafLabels t × RealLeafLabels u

/-- **Decision-tree evaluation with real outputs.** Starting at the root, follow the branch
specified by each inspected bit and return the number on the leaf reached.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Definition 3.13, p. 73, describes traversal to a real-labeled leaf without
repeated path queries. The evaluator on these labeled trees, including repeated queries, is
defined here. -/
def readLeaf {E : Type*} : (T : StatMech.OSSS.DecisionTree E) → T.RealLeafLabels → (E → Bool) → ℝ
  | .leaf _, b, _ => b
  | .node i t u, b, x => if x i then t.readLeaf b.1 x else u.readLeaf b.2 x

private lemma leaf_eq {E : Type*} [DecidableEq E] (T : StatMech.OSSS.DecisionTree E)
    (b : T.RealLeafLabels) (a x : E → Bool) (h : ∀ i ∈ T.queried a, x i = a i) :
    T.readLeaf b x = T.readLeaf b a := by
  induction T with
  | leaf _ => rfl
  | node i t u ht hu =>
    have here : x i = a i := h i (mem_insert_self ..)
    cases e : a i <;> simp only [readLeaf,here,e,Bool.false_eq_true,ite_true,ite_false]
    · exact hu _ (fun j hj => h j (by simp [queried,e,hj]))
    · exact ht _ (fun j hj => h j (by simp [queried,e,hj]))

/-- **A reached leaf forces a Fourier correlation.** Fix a decision-tree run in a tree with a real
number at each leaf. If that run queries $k$ distinct positions and returns value
$b$, some parity of those positions has coefficient of magnitude at least $|b|/2^k$ for the
real-valued output function.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 3.30, p. 89, asks for a spectral maximum of at least $|b|/2^k$ from
a depth-$k$ leaf of label $b$. For an actual run the support restricted to its queried
positions and the bound using distinct positions when queries repeat are proved here. -/
theorem shallow_leaf_fourier_correlation {n : ℕ} (T : StatMech.OSSS.DecisionTree (Fin n))
    (label : T.RealLeafLabels) (a : BoolCube n) :
    let J := T.queried a
    let f := T.readLeaf label
    ∃ S ∈ J.powerset, |f a|/2^J.card ≤ |boolFourierCoeff n f S| := by
  classical
  intro J f
  let pin (x : BoolCube n) (i : Fin n) := if i ∈ J then a i else x i
  have fixed (x) : f (pin x) = f a := by
    exact leaf_eq T label a (pin x) (by
      intro i hi; simp [pin,show i ∈ J from hi])
  have avg (S : Finset (Fin n)) : (𝔼 x, cubeChi n S (pin x)) =
      if S ⊆ J then cubeChi n S a else 0 := by
    by_cases sub : S ⊆ J
    · simp only [sub,ite_true]; have eq x : cubeChi n S (pin x) = cubeChi n S a := by
        apply prod_congr rfl; intro i hi; simp [pin,sub hi]
      simp [eq]
    · simp only [sub,ite_false]; obtain ⟨i,hi,hj⟩ := not_subset.mp sub
      have equiv x : pin (flipCoord x i) = flipCoord (pin x) i := by
        funext j; by_cases e : j = i
        · subst j; simp [pin,hj]
        · simp [pin,flipCoord_apply_of_ne _ e]
      have neg x : cubeChi n S (pin (flipCoord x i)) = -cubeChi n S (pin x) := by
        simp [equiv,cubeChi_flipCoord,hi]
      have eq := expect_comp_flipCoord (fun x => cubeChi n S (pin x)) i
      simp only [neg,expect_neg_distrib] at eq; linarith
  have repr : f a = ∑ S ∈ J.powerset, boolFourierCoeff n f S * cubeChi n S a := by
    calc _ = 𝔼 x, f (pin x) := by simp [fixed]
         _ = 𝔼 x, ∑ S, boolFourierCoeff n f S * cubeChi n S (pin x) :=
           expect_congr rfl fun x _ => (sum_boolFourierCoeff_mul_cubeChi f _).symm
         _ = _ := by
           simp only [expect_sum_comm, ← mul_expect,avg,mul_ite,mul_zero]
           rw [← sum_filter]; congr 1; ext; simp
  obtain ⟨S,hs,maxi⟩ := exists_max_image J.powerset (fun U => |boolFourierCoeff n f U|)
    (powerset_nonempty _)
  refine ⟨S,hs,(div_le_iff₀ (by positivity)).mpr ?_⟩
  conv_lhs => rw [repr]
  calc _ ≤ ∑ U ∈ J.powerset, |boolFourierCoeff n f U * cubeChi n U a| := abs_sum_le_sum_abs ..
       _ ≤ ∑ _U ∈ J.powerset, |boolFourierCoeff n f S| := sum_le_sum fun U hU => by
         rcases cubeChi_eq_one_or_neg_one U a with e|e <;> simpa [e] using maxi U hU
       _ = _ := by simp [mul_comm]

end StatMech.OSSS.DecisionTree
