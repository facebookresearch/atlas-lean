/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Classical in
/-- **Exact distinguishing advantage of a marginal of a linear bit generator.**
A uniform $m$-bit seed is mapped linearly over the binary field to $k$ observed bits;
these can in particular be a chosen subset of a longer linear output. Write $r$ for the
image dimension. For any Boolean acceptance set the absolute difference between the
acceptance probabilities on generated and uniform words is at most $1-2^r/2^k$, and for
some acceptance set the generated probability exceeds the uniform one by exactly
$1-2^r/2^k$. No independence of the observed bits or injectivity of the seed map is assumed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Proposition 6.31, p. 154, and the variation-distance formula of Exercise
1.23(a), pp. 37–38. The proposition characterizes independence of the observed linear bits; the
exercise asks for a characterization of variation distance. The exact rank-deficient advantage
and its attainment by some acceptance set are proved here. -/
theorem linear_marginal_advantage {m k : ℕ} (L : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) :
    let prob := fun (A : Finset (Fin k → ZMod 2)) =>
      ((univ.filter fun x => L x ∈ A).card : ℚ) / 2^m
    let ref := fun (A : Finset (Fin k → ZMod 2)) => (A.card:ℚ) / 2^k
    let r := Module.finrank (ZMod 2) (LinearMap.range L)
    (∀ A, |prob A-ref A| ≤ 1-(2:ℚ)^r/2^k) ∧ ∃ A, prob A-ref A=1-(2:ℚ)^r/2^k := by
  classical
  intro prob ref r
  let I := univ.image L
  let K := (univ.filter fun x => L x=0).card
  have hI : I.card=2^r := by
    have mem (x : Fin k → ZMod 2) : x∈I ↔ x∈LinearMap.range L := by
      simp only [I,mem_image,mem_univ,true_and,LinearMap.mem_range]
    let e : I ≃ LinearMap.range L :=
      { toFun := fun v => ⟨v,(mem _).mp v.property⟩
        invFun := fun v => ⟨v,(mem _).mpr v.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc I.card = Fintype.card (LinearMap.range L) := by
            simpa only [Fintype.card_coe] using Fintype.card_congr e
         _ = 2^r := by rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  have fiber y (hy : y∈I) : (univ.filter fun x => L x=y).card=K := by
    apply AddMonoidHom.card_fiber_eq_of_mem_range L.toAddMonoidHom
    · simpa [I] using hy
    · exact ⟨0,L.map_zero⟩
  have count (A : Finset (Fin k → ZMod 2)) : (univ.filter fun x => L x∈A).card =
      (A∩I).card*K := by
    let src := univ.filter fun x => L x∈A
    have map : ∀ x∈src,L x∈A∩I := fun x hx =>
      mem_inter.mpr ⟨(mem_filter.mp hx).2,mem_image_of_mem L (mem_univ x)⟩
    rw [card_eq_sum_card_fiberwise map]; calc _ = ∑ _y ∈ A∩I,K := by
                                                apply sum_congr rfl; intro y h
                                                rw [← fiber y (mem_inter.mp h).2]
                                                congr 1; ext x; simp [src]; grind
                                             _ = _ := by simp
  have size : I.card*K=2^m := by simpa [ZMod.card] using (count univ).symm
  have den : (I.card:ℚ)>0 := by rw [hI]; positivity
  have pp A : prob A=((A∩I).card:ℚ)/I.card := by
    dsimp only [prob]; rw [count, Nat.cast_mul]; apply (div_eq_div_iff (by positivity) den.ne').2
    have s : (I.card:ℚ)*K=2^m := by exact_mod_cast size
    rw [← s]; ring
  have tot : I.card≤2^k := by simpa [ZMod.card] using card_le_univ I
  have upper A : prob A-ref A ≤ 1-(2:ℚ)^r/2^k := by
    rw [pp, ← show (I.card:ℚ)=2^r by exact_mod_cast hI]; dsimp only [ref]
    have a := card_le_card (inter_subset_left (s₁ := A) (s₂ := I))
    have b := card_le_card (inter_subset_right (s₁ := A) (s₂ := I))
    have t : (I.card:ℚ)≤2^k := by exact_mod_cast tot
    have a' : ((A∩I).card:ℚ)≤A.card := by exact_mod_cast a
    have b' : ((A∩I).card:ℚ)≤I.card := by exact_mod_cast b
    field_simp; nlinarith only [mul_nonneg (sub_nonneg.mpr b') (sub_nonneg.mpr t),
      mul_nonneg den.le (sub_nonneg.mpr a')]
  constructor
  · intro A; rw [abs_le]; refine ⟨?_,upper A⟩
    have h := upper Aᶜ; have c1 : prob Aᶜ=1-prob A := by
      have eq : (univ.filter fun x => L x∈Aᶜ)=(univ.filter fun x => L x∈A)ᶜ := by ext; simp
      dsimp only [prob]; rw [eq,card_compl]; push_cast [Nat.cast_sub (card_le_univ _)]
      simp [ZMod.card]; field_simp
    have c2 : ref Aᶜ=1-ref A := by
      dsimp only [ref]; rw [card_compl]; push_cast [Nat.cast_sub (card_le_univ _)]
      simp [ZMod.card]; field_simp
    rw [c1,c2] at h; linarith
  · refine ⟨I,?_⟩; rw [pp,inter_self,div_self den.ne']; simp [ref,hI]

end MathlibExt.Complexity
