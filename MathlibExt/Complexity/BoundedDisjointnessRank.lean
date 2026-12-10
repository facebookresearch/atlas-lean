/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol Matrix

/-- **Rank of bounded-set disjointness.** Alice and Bob each hold a subset of an $n$-element
universe with at most $k$ elements. Their Boolean output is one exactly for disjoint inputs.
The zero-one communication matrix has real rank equal to the number of legal inputs to one
player. Consequently that number is at most $2^d$ for any correct deterministic binary
protocol of worst-case depth $d$. The formula includes $k=0$ and $k\ge n$.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 2, Theorem 2.11 and the bounded-set application, pp.
35–37. -/
theorem bounded_disjointness_rank (n k : ℕ) :
    let U := {s : Finset (Fin n) // s.card ≤ k}
    let f := fun x y : U => decide (Disjoint x.val y.val)
    (commMatrix ℝ f).rank = Fintype.card U ∧
      ∀ p : Protocol U U, p.Computes f → Fintype.card U ≤ 2 ^ p.depth := by
  classical
  intro U f
  let Z : Matrix U U ℝ := of fun s t => if t.val ⊆ s.val then 1 else 0
  have unit : IsUnit Z := by
    apply Matrix.mulVec_injective_iff_isUnit.mp; intro a b eq
    have row (x : U) : ∑ y, Z x y * a y = ∑ y, Z x y * b y := congrFun eq x
    have bycard (d : ℕ) (x : U) (h : x.val.card = d) : a x = b x := by
      induction d using Nat.strong_induction_on generalizing x with
      | ind d ih =>
        have rest : ∑ y ∈ univ.erase x, Z x y * a y = ∑ y ∈ univ.erase x, Z x y * b y := by
          apply sum_congr rfl; intro y hy; by_cases sub : y.val ⊆ x.val
          · have ne : y.val ≠ x.val := fun z => (ne_of_mem_erase hy) (Subtype.ext z)
            have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
            rw [ih _ (lt.trans_eq h) y rfl]
          · simp only [Z,Matrix.of_apply,ite_eq_right sub,zero_mul]
        have r := row x; rw [← sum_erase_add _ _ (mem_univ x), ← sum_erase_add univ
          (fun y => Z x y * b y) (mem_univ x),rest] at r
        have self : Z x x = 1 := ite_eq_left (Subset.rfl : x.val ⊆ x.val)
        simpa only [self,one_mul,add_right_inj] using r
    exact funext fun x => bycard _ x rfl
  let D : Matrix U U ℝ := diagonal fun s => (-1:ℝ)^s.val.card
  have factor : commMatrix ℝ f = Z * D * Z.transpose := by
    ext x y
    simp only [commMatrix,f,decide_eq_true_eq]
    rw [Matrix.mul_apply]
    simp only [D,Matrix.mul_diagonal,Matrix.transpose_apply,Z,Matrix.of_apply]
    let I := x.val ∩ y.val
    have all : (∑ z : U, (if z.val ⊆ x.val then (1:ℝ) else 0)*(-1)^z.val.card*
        (if z.val ⊆ y.val then 1 else 0)) = ∑ z ∈ I.powerset, (-1:ℝ)^z.card := by
      let pack (z : ↥I.powerset) : U := ⟨z.val,(card_le_card ((mem_powerset.mp z.property).trans
        inter_subset_left)).trans x.property⟩
      have inj : Function.Injective pack := fun z w e =>
        Subtype.ext (congrArg (fun t : U => t.val) e)
      let V := univ.image pack
      rw [← sum_subset (subset_univ V) (fun z _ hz => ?_),
        sum_image (g := pack) (fun _ _ _ _ h => inj h)]
      · rw [← sum_attach I.powerset]; apply sum_congr rfl; intro z _
        have h := mem_powerset.mp z.property
        simp [pack,h.trans inter_subset_left,h.trans inter_subset_right]
      · by_cases s : z.val ⊆ x.val <;> by_cases t : z.val ⊆ y.val <;> simp_all only [ite_true,
          ite_false,zero_mul,mul_zero,one_mul,mul_one]
        exact (hz (mem_image.mpr ⟨⟨z.val,mem_powerset.mpr (subset_inter s t)⟩,mem_univ _,rfl⟩)).elim
    rw [all]; have cancel := Finset.sum_powerset_neg_one_pow_card (x := I)
    by_cases dis : Disjoint x.val y.val
    · rw [show I = ∅ from disjoint_iff_inter_eq_empty.mp dis]; simp [dis]
    · rw [ite_eq_right (fun h => dis (disjoint_iff_inter_eq_empty.mpr h))] at cancel
      simpa [commMatrix,f,dis] using (show (0:ℝ) = ∑ z ∈ I.powerset, (-1:ℝ)^z.card by
        exact_mod_cast cancel.symm)
  have full : (commMatrix ℝ f).rank = Fintype.card U := by
    rw [factor,Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((isUnit_iff_isUnit_det _).mp (unit.mul ?_))]
    · rw [rank_transpose]; obtain ⟨u,hu⟩ := unit; rw [← hu,rank_unit]
    · apply (isUnit_iff_isUnit_det _).mpr; simp only [D,det_diagonal,isUnit_iff_ne_zero]
      exact prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by norm_num)
  exact ⟨full,fun p h => full ▸ rank_le_two_pow_depth (K := ℝ) h⟩

end MathlibExt.Computability.CommunicationComplexity
