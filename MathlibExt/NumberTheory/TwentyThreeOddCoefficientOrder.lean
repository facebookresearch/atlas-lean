/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace OddIndexOrder
open PowerSeries

/-- The coefficient ring, in the basis one and a root of X²+X−1. -/
public abbrev O := QuadraticAlgebra ℤ 1 (-1)
/-- The same quadratic presentation after reducing both coefficients modulo two. -/
public abbrev F := QuadraticAlgebra (ZMod 2) 1 (-1)
private abbrev α : O := ⟨0,1⟩
private abbrev δ : O := ⟨1,2⟩
private noncomputable abbrev v : ℤ⟦X⟧ := (X * qEulerProduct 1 * qEulerProduct 23)^2
private lemma evenCoeff {n : ℕ} (hn : Odd n) : (2:ℤ) ∣ coeff n v := by
  let f := Int.castRingHom (ZMod 2)
  let s := X * qEulerProduct 1 * qEulerProduct 23
  have ex := FiniteField.PowerSeries.expand_card (PowerSeries.map f s)
  have e : PowerSeries.map f v=expand 2 (by decide) (PowerSeries.map f s) := by
    simpa only [ZMod.card, v, s, map_pow] using ex.symm
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  change f _=0; rw [← coeff_map, e, coeff_expand_of_not_dvd 2 (by decide) _]
  obtain ⟨k,h⟩ := hn; omega
private def sub : Subring O where
  carrier := {x | (2:ℤ) ∣ x.im}
  one_mem' := by decide
  zero_mem' := by decide
  neg_mem' {x} hx := dvd_neg.mpr hx
  add_mem' hx hy := dvd_add hx hy
  mul_mem' {x y} hx hy := dvd_add (dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left hx _))
    (dvd_mul_of_dvd_right hy _)
private lemma expr (x : O) : (x.re:O)+x.im*α=x := by ext <;> simp [α]
private lemma exprδ (a b : ℤ) : (a:O)+b*δ=⟨a+b,2*b⟩ := by ext <;> simp [δ]; ring
private lemma spanα : Subring.closure ({α} : Set O)=⊤ := by
  apply top_unique; intro x _; rw [←expr x]
  exact Subring.add_mem _ (intCast_mem ..) (Subring.mul_mem _ (intCast_mem ..)
    (Subring.subset_closure (Set.mem_singleton _)))
private lemma spanδ : Subring.closure ({δ} : Set O)=sub := by
  refine le_antisymm (Subring.closure_le.mpr
    (Set.singleton_subset_iff.mpr (by decide : 2 ∣ (2 : ℤ)))) ?_
  intro x hx; obtain ⟨z,hz⟩ : (2:ℤ) ∣ x.im := hx
  have e : ((x.re-z:ℤ):O)+z*δ=x := by rw [exprδ]; ext <;> simp [hz]
  rw [←e]; exact Subring.add_mem _ (intCast_mem ..) (Subring.mul_mem _
    (intCast_mem ..) (Subring.subset_closure (Set.mem_singleton _)))
private def parity : O →+ ZMod 2 where
  toFun z := z.im
  map_zero' := by decide
  map_add' x y := by simp
private lemma index : sub.toAddSubgroup.index=2 := by
  have e : sub.toAddSubgroup=parity.ker := by
    ext x; exact (ZMod.intCast_zmod_eq_zero_iff_dvd x.im 2).symm
  have sur : Function.Surjective parity := by
    intro x; obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x; exact ⟨⟨0,a⟩,rfl⟩
  rw [e, AddSubgroup.index, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
    parity sur).toEquiv, Nat.card_eq_fintype_card, ZMod.card]
private lemma conductor (x : O) : (∀ y : O,x*y∈sub) ↔ x∈Ideal.span {(2:O)} := by
  rw [Ideal.mem_span_singleton]; constructor
  · intro h; have hx := h 1; rw [mul_one] at hx
    obtain ⟨b,hb⟩ : (2:ℤ) ∣ x.im := hx
    obtain ⟨a,ha⟩ : (2:ℤ) ∣ x.re*1+x.im*0+(-1)*x.im*1 := h α
    refine ⟨⟨a+b,b⟩,QuadraticAlgebra.ext ?_ ?_⟩
    · change x.re=2*(a+b)+1*0*b; omega
    · change x.im=2*b+0*(a+b)+(-1)*0*b; omega
  · rintro ⟨z,rfl⟩ y; rw [mul_assoc]; use (z*y).im
    change 2*_+0*_+(-1)*0*_=2*_; ring
private lemma difference (x : O) : x-star x=(x.im:O)*δ := by
  ext <;> simp [δ,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]; ring
/-- Reduction on the two integral coordinates. -/
public def reduce : O →+* F where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := by decide
  map_one' := by decide
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
private lemma residue : Function.Surjective reduce ∧ RingHom.ker reduce=Ideal.span {(2:O)} ∧
    Nat.card F=4 ∧ IsField F := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨a,b⟩; obtain ⟨i,rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective b; exact ⟨⟨i,j⟩,rfl⟩
  · ext x; change reduce x=0 ↔ _; rw [Ideal.mem_span_singleton]; constructor
    · intro h; obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.re 2).mp
        (congrArg QuadraticAlgebra.re h)
      obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.im 2).mp
        (congrArg QuadraticAlgebra.im h)
      exact ⟨⟨a,b⟩, QuadraticAlgebra.ext (by change x.re=2*a+1*0*b; omega)
        (by change x.im=2*b+0*a+(-1)*0*b; omega)⟩
    · rintro ⟨z,rfl⟩; rw [map_mul,show reduce 2=0 by decide +kernel,zero_mul]
  · rw [Nat.card_congr (QuadraticAlgebra.equivProd _ _),Nat.card_prod,Nat.card_eq_fintype_card,
      ZMod.card]
  · refine ⟨⟨0,1,by decide⟩,mul_comm,?_⟩; rintro ⟨a,b⟩
    intro hn
    obtain ⟨c,d,h⟩ := (by decide +kernel : ∀ a b : ZMod 2, (⟨a,b⟩:F)≠0 →
      ∃ x y : ZMod 2,(⟨a,b⟩:F)*⟨x,y⟩=1) a b hn
    exact ⟨⟨c,d⟩,h⟩
end OddIndexOrder
open OddIndexOrder PowerSeries

/-- **The odd-index coefficient order of the two level-twenty-three newforms.**
Let α²+α=1 and δ=2α+1. Assume the normalized eigenform has coefficients aₙ=uₙ+vₙα,
with integral uₙ, and that the series with coefficients vₙ is the square of q times the Euler
products at q and q²³, meaning q²E(q)²E(q²³)². Assume a₂=α and a₃=−δ. The coefficients
at odd good primes generate the same order as all odd coefficients: ℤ[δ], of index two and
conductor 2ℤ[α]. All coefficients generate ℤ[α]. The differences from the conjugate generate
the ideal (2δ) at odd indices and (δ) without the restriction. At two the full residue field
has four elements, but every odd coefficient reduces into its two-element prime subfield.

Source: K. Ribet and W. Stein, *Lectures on Serre’s conjectures*, posed as
[Exercise 10, p. 54](https://wstein.org/papers/serre/ribet-stein.pdf#page=58), with the eta
product in [Solution 10, p. 59](https://wstein.org/papers/serre/ribet-stein.pdf#page=63).
The exact orders and difference ideals are derived here; no Galois descent is assumed. -/
public theorem the_odd_index_coefficient_order_of_the_two_level_twenty_three_newforms
    (a : ℕ → O) (u : ℕ → ℤ)
    (ha : ∀ n, a n = ⟨u n, coeff n ((X * qEulerProduct 1 * qEulerProduct 23) ^ 2)⟩)
    (h2 : a 2 = ⟨0, 1⟩) (h3 : a 3 = -(⟨1, 2⟩ : O)) :
    let δ : O := ⟨1,2⟩; let S := Subring.closure ({δ} : Set O)
    δ^2=5 ∧ Subring.closure (a '' {p | p.Prime ∧ Odd p ∧ p≠23})=S ∧
    Subring.closure (a '' {n | Odd n})=S ∧ Subring.closure (Set.range a)=⊤ ∧
    S.toAddSubgroup.index=2 ∧ (∀ x : O, (∀ y, x*y∈S) ↔ x∈Ideal.span {(2:O)}) ∧
    Ideal.span ((fun n => a n-star (a n)) '' {n | Odd n})=Ideal.span {2*δ} ∧
    Ideal.span (Set.range fun n => a n-star (a n))=Ideal.span {δ} ∧
    Function.Surjective reduce ∧ RingHom.ker reduce=Ideal.span {(2:O)} ∧ Nat.card F=4 ∧
    IsField F ∧ reduce (a 2)≠0 ∧ reduce (a 2)≠1 ∧ ∀ n, Odd n → (reduce (a n)).im=0 := by
  have even (n : ℕ) (h : Odd n) : 2∣(a n).im := by rw [ha]; exact evenCoeff h
  have cls (U : Set ℕ) (h : 3∈U) (H : ∀ n∈U, Odd n) : Subring.closure (a '' U)=sub := by
    refine le_antisymm (Subring.closure_le.mpr ?_) ?_
    · rintro _ ⟨n,hn,rfl⟩; exact even n (H n hn)
    · rw [←spanδ]; apply Subring.closure_le.mpr; rw [Set.singleton_subset_iff]
      have m := Subring.subset_closure (Set.mem_image_of_mem a h); rw [h3] at m
      exact neg_mem_iff.mp m
  dsimp only; rw [spanδ]; refine ⟨by decide,cls _ (by decide) (fun _ h => h.2.1),
    cls _ (by decide) (fun _ h => h),?_,index,conductor,?_,?_,residue.1,residue.2.1,
    residue.2.2.1,residue.2.2.2,by rw [h2]; decide,by rw [h2]; decide,?_⟩
  · apply top_unique; rw [←spanα]; apply Subring.closure_mono; rw [Set.singleton_subset_iff]
    exact ⟨2,h2⟩
  · apply le_antisymm <;> apply Ideal.span_le.mpr
    · rintro _ ⟨n,hn,rfl⟩; change a n-star (a n) ∈ Ideal.span {2*δ}
      rw [difference,Ideal.mem_span_singleton]
      obtain ⟨k,hk⟩ := even n hn; use (k:O); rw [hk]; push_cast; ring
    · rw [Set.singleton_subset_iff]; have m := Ideal.subset_span (Set.mem_image_of_mem
        (fun n => a n-star (a n)) (by decide : 3∈({n : ℕ | Odd n} : Set ℕ)))
      rw [h3] at m; have e : -(⟨1,2⟩:O)-star (-(⟨1,2⟩:O))= -(2*δ) := by decide
      rw [e] at m; exact neg_mem_iff.mp m
  · apply le_antisymm <;> apply Ideal.span_le.mpr
    · rintro _ ⟨n,rfl⟩; change a n-star (a n) ∈ Ideal.span {δ}
      rw [difference,Ideal.mem_span_singleton]; exact ⟨_,mul_comm ..⟩
    · rw [Set.singleton_subset_iff]
      have m := Ideal.subset_span (Set.mem_range_self (f:=fun n => a n-star (a n)) 2)
      rw [h2] at m; exact m
  · exact fun n h => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (even n h)

end MetaMathlibExt
