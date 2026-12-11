/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic

/-!
# Two descriptions of the good cyclotomic Euler denominator

Above a good prime all the residue degrees are equal. On the character side, evaluation
has image the full group of roots of unity of that order, with equal fibers.
-/

namespace MetaMathlibExt
open Polynomial Ideal NumberField Finset
noncomputable section

private def ev {m : ℕ} (u : (ZMod m)ˣ) : DirichletCharacter ℂ m →* ℂˣ :=
  (MonoidHom.eval u).comp MulChar.mulEquivToUnitHom.toMonoidHom

private theorem charFactor {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) (t : ℂ) :
    ∏ χ : DirichletCharacter ℂ m, (1-χ u*t) =
      (1-t^orderOf u)^(m.totient / orderOf u) := by
  classical
  let e := ev u
  have eval (χ : DirichletCharacter ℂ m) : ((e χ : ℂˣ) : ℂ) = χ u := rfl
  let : Finite e.range := Finite.of_surjective _ e.rangeRestrict_surjective
  let : Fintype e.range := Fintype.ofFinite _
  let : Fintype e.rangeRestrict.ker := Fintype.ofFinite _
  let f := orderOf u
  have f0 : 0<f := orderOf_pos u
  let : NeZero f := ⟨f0.ne'⟩
  have imageCard : Nat.card e.range = f := by
    apply Nat.dvd_antisymm
    · obtain ⟨z,hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=e.range)
      rw [←hz]; apply orderOf_dvd_of_pow_eq_one
      obtain ⟨χ,rfl⟩ := e.rangeRestrict_surjective z
      apply Subtype.ext; apply Units.ext
      change (χ u)^f=1; rw [← map_pow,←Units.val_pow_eq_pow_val,pow_orderOf_eq_one]; simp
    · apply orderOf_dvd_of_pow_eq_one
      apply Units.ext; by_contra h
      obtain ⟨χ,hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod m) ℂ h
      have H : (e.rangeRestrict χ)^(Fintype.card e.range)=1 := pow_card_eq_one
      have E := congrArg (fun z : e.range ↦ ((z.val : ℂˣ) : ℂ)) H
      change (χ u)^(Fintype.card e.range)=1 at E
      apply hχ; rw [Units.val_pow_eq_pow_val,map_pow, Nat.card_eq_fintype_card,E]
  have size : Fintype.card e.range=f := by rwa [←Nat.card_eq_fintype_card]
  have kerSize (z : e.range) : Fintype.card {χ // e.rangeRestrict χ=z} =
      Fintype.card e.rangeRestrict.ker := Fintype.card_congr
        (MonoidHom.fiberEquivKerOfSurjective e.rangeRestrict_surjective z)
  have count : Fintype.card e.rangeRestrict.ker = m.totient/f := by
    symm; apply Nat.div_eq_of_eq_mul_left f0
    have H := Fintype.card_congr (Equiv.sigmaFiberEquiv e.rangeRestrict)
    simp only [Fintype.card_sigma,kerSize,sum_const,card_univ,size,nsmul_eq_mul] at H
    have hc : Fintype.card (DirichletCharacter ℂ m)=m.totient := by
      rw [←Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
        Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
    rw [hc,mul_comm] at H; exact H.symm
  have inRoots (z : e.range) : ((z.val:ℂˣ):ℂ)∈nthRootsFinset f 1 := by
    rw [mem_nthRootsFinset f0]; obtain ⟨χ,rfl⟩ := e.rangeRestrict_surjective z
    change (χ u)^f=1; rw [←map_pow,←Units.val_pow_eq_pow_val,pow_orderOf_eq_one]; simp
  obtain ⟨z,hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=e.range)
  have prim : IsPrimitiveRoot ((z.val:ℂˣ):ℂ) f := by
    have H := IsPrimitiveRoot.orderOf ((z.val:ℂˣ):ℂ)
    rwa [orderOf_units,Subgroup.orderOf_coe,hz,imageCard] at H
  let g (a : e.range) : ↥(nthRootsFinset f (1:ℂ)) := ⟨a.val.val,inRoots a⟩
  have bij : Function.Bijective g := by
    constructor
    · intro a b h; apply Subtype.ext; apply Units.ext; exact congrArg Subtype.val h
    · intro a; obtain ⟨i,_,hi⟩ := prim.eq_pow_of_pow_eq_one ((mem_nthRootsFinset f0 _).mp a.2)
      exact ⟨z^i,Subtype.ext hi⟩
  have product : (∏ a : e.range, (1-a.val.val*t))=1-t^f := by
    calc _ = ∏ a : ↥(nthRootsFinset f (1:ℂ)), (1 - a.val*t) :=
              Fintype.prod_equiv (Equiv.ofBijective g bij) _ _ (fun _ ↦ rfl)
         _ = _ := by change (∏ a : ↥(nthRootsFinset f (1:ℂ)), (fun z : ℂ ↦ 1-z*t) a.val) = _
                     rw [@Finset.prod_coe_sort _ _ _ _ (fun z : ℂ ↦ 1-z*t)]
                     simpa using (prim.pow_sub_pow_eq_prod_sub_mul 1 t f0).symm
  rw [←Fintype.prod_fiberwise e.rangeRestrict]
  calc _ = ∏ a : e.range, (1-a.val.val*t)^(Fintype.card e.rangeRestrict.ker) := by
             apply prod_congr rfl; intro a _
             calc _ = ∏ _χ : {χ // e.rangeRestrict χ=a}, (1-a.val.val*t) := by
                       apply prod_congr rfl; intro χ _
                       exact congrArg (fun z : e.range ↦ 1-z.val.val*t) χ.2
                  _ = _ := by simp [kerSize]
       _ = _ := by rw [Finset.prod_pow,product,count]

/-- **Good local Euler denominators of a cyclotomic field agree on ideals and characters.**
For $K=\mathbb Q(\zeta_m)$ and a prime $p\nmid m$, let $f$ be the order of $p$ in $(\mathbb
Z/m\mathbb Z)^\times$. Then $\prod_{\mathfrak p\mid p}(1-T^{\deg\mathfrak
p})=(1-T^f)^{\varphi(m)/f}=\prod_\chi(1-\chi(p)T)$, the last product over the Dirichlet characters
modulo $m$.

Source: Kiran S. Kedlaya, UCSD Math 204C, Spring 2015, *Dedekind zeta functions*, p. 1,
cyclotomic example, <https://kskedlaya.org/math204c-spr15/dedekind-zeta.pdf#page=1>.
The residue degree, ramification and degree of cyclotomic fields are taken as known. -/
public theorem cyclotomic_good_prime_euler_products (m p : ℕ) [NeZero m] [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] (hp : ¬p∣m) :
    let I : Ideal ℤ := span {(p:ℤ)}
    let f := orderOf (p : ZMod m)
    (∏ P : I.primesOver (𝓞 K), (1-X^(P.val.inertiaDeg ℤ) : ℂ[X])) =
      (1-X^f)^(m.totient/f) ∧
    (∏ χ : DirichletCharacter ℂ m, (1-C (χ p)*X : ℂ[X])) = (1-X^f)^(m.totient/f) := by
  classical
  let I : Ideal ℤ := span {(p:ℤ)}
  let f := orderOf (p : ZMod m)
  let u := ZMod.unitOfCoprime p ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr hp)
  have e : orderOf u=f := orderOf_units.symm
  have pos : 0<f := e ▸ orderOf_pos u
  have gal : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  have count := I.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (𝓞 K) Gal(K/ℚ)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hp,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hp,one_mul,
    IsGalois.card_aut_eq_finrank,IsCyclotomicExtension.Rat.finrank m K] at count
  constructor
  · change (∏ P : I.primesOver (𝓞 K), (1-X^(P.val.inertiaDeg ℤ):ℂ[X])) = _
    have H (P : I.primesOver (𝓞 K)) : P.val.inertiaDeg ℤ=f := by
      let := P.2.1; let := P.2.2; exact IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K P hp
    simp only [H,prod_const,card_univ]; congr 1
    rw [←Nat.card_eq_fintype_card]
    exact (Nat.div_eq_of_eq_mul_left pos count.symm).symm
  · apply Polynomial.funext; intro t
    simpa [eval_prod,eval_pow,eval_sub,eval_mul,f,←e,u] using charFactor u t

end
end MetaMathlibExt
