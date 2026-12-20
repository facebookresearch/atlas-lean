/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# The three cubic periods in the thirteenth cyclotomic field

## References

* Keith Conrad, *Linear independence of characters*, Example 3.9, p. 6.
-/

open Polynomial IsCyclotomicExtension
namespace IsPrimitiveRoot

private lemma ir13 : Irreducible (X^3+X^2-C 4*X+1 : ℚ[X]) := by
  let f : ℤ[X] := X^3+X^2-C 4*X+1
  have mon : f.Monic := by dsimp [f]; monicity!
  have F : f.map (Int.castRingHom (ZMod 2))=X^3+X^2+1 := by
    simp only [f,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_mul,map_X,map_C,Polynomial.map_one,Int.coe_castRingHom,Int.cast_ofNat]
    rw [show (4:ZMod 2)=0 by decide,C_0,zero_mul,sub_zero]
  have ir : Irreducible (f.map (Int.castRingHom (ZMod 2))) := by
    rw [F]; apply irreducible_of_degree_le_three_of_not_isRoot (by
      have nd : (X^3+X^2+1 : (ZMod 2)[X]).natDegree=3 := by compute_degree!
      rw [nd]; decide) (by
      intro t h; exact (by decide : ∀ t : ZMod 2, t^3+t^2+1≠0) t (by simpa [IsRoot.def] using h))
  simpa [f,C_ofNat] using (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (mon.irreducible_of_irreducible_map _ f ir)

/-- **An exact orbit and stabilizer for the cubic period of conductor thirteen.**
Let $L=\mathbb Q(z)$ be the thirteenth cyclotomic field, with $z$ a primitive thirteenth
root of unity, and identify $\mathrm{Gal}(L/\mathbb Q)$ with the units modulo $13$ by
$\sigma(z)=z^a$. Let $H=\{1,5,8,12\}$ and let $A$, $B$, $C$ be the sums of $z^a$ over $a$ in
$H$, $2H=\{2,3,10,11\}$ and $4H=\{4,6,7,9\}$. Then the minimal polynomial of $A$ over
$\mathbb Q$ is $X^3+X^2-4X+1$, the orbit of $A$ under $\mathrm{Gal}(L/\mathbb Q)$ is exactly
$\{A,B,C\}$, and the stabilizer of $A$ is exactly $H$ under that identification.

Source: Keith Conrad, [*Linear independence of characters*](https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf), Example 3.9, p. 6, which
reports the polynomial product numerically; the exact proof is given here. -/
public theorem thirteenth_cyclotomic_cubic_period_orbit {L : Type*} [Field L] [CharZero L]
    [IsCyclotomicExtension {13} ℚ L] (z : L) (hz : IsPrimitiveRoot z 13) :
    let A := z+z^5+z^8+z^12; let B := z^2+z^3+z^10+z^11; let Cc := z^4+z^6+z^7+z^9
    minpoly ℚ A=X^3+X^2-C 4*X+1 ∧ Set.range (fun σ : L ≃ₐ[ℚ] L => σ A)={A,B,Cc} ∧
      ∀ σ : L ≃ₐ[ℚ] L, σ A=A ↔ σ z ∈ ({z,z^5,z^8,z^12} : Set L) := by
  classical
  intro A B Cc
  let G := L ≃ₐ[ℚ] L
  let E := autEquivPow L (cyclotomic.irreducible_rat (by decide : 0<13))
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have cyc : ∑ j ∈ Finset.range 13, z^j=0 := by
    have H := hz.isRoot_cyclotomic (by decide : 0<13)
    simpa [cyclotomic_prime,IsRoot.def] using H
  have rel : A^3+A^2-4*A+1=0 := by
    dsimp [A]; rw [Finset.sum_range_succ] at cyc
    norm_num [Finset.sum_range_succ] at cyc
    linear_combination ((1)*z^24+(-1)*z^23+(3)*z^20+(-3)*z^19
      +(3)*z^17+(-3)*z^15+(9)*z^13+(-7)*z^12+(-1)*z^11+(2)*z^10
      +(6)*z^9+(-7)*z^8+(1)*z^7+(6)*z^6+(-4)*z^5+(-1)*z^4
      +(5)*z^2+(-5)*z^1+(1)*z^0)*cyc
  let f : ℚ[X] := X^3+X^2-C 4*X+1
  have mon : f.Monic := by dsimp [f]; monicity!
  have he : aeval A f=0 := by simpa [f,map_ofNat] using rel
  have m := (minpoly.eq_of_irreducible_of_monic ir13 he mon).symm
  have vals (σ : G) : σ A =
      z^(E σ).val.val+z^(5*(E σ).val.val%13)+z^(8*(E σ).val.val%13)+z^(12*(E σ).val.val%13) := by
    have H := autEquivPow_apply_of_pow_eq_one L (cyclotomic.irreducible_rat (by decide : 0<13))
      σ hz.pow_eq_one
    have rm (j : ℕ) : z^(j%13)=z^j := hz.eq_orderOf ▸ pow_mod_orderOf z j
    dsimp [A]; rw [map_add,map_add,map_add,map_pow,map_pow,map_pow,H]; simp only [rm,←pow_mul]; ring
  have table (σ : G) : σ A = if (E σ).val.val ∈ ({1,5,8,12} : Finset ℕ) then A else
      if (E σ).val.val ∈ ({2,3,10,11} : Finset ℕ) then B else Cc := by
    have e := vals σ; have h := (E σ).val.val_lt
    have n := (ZMod.val_ne_zero _).mpr (E σ).ne_zero
    interval_cases k : (E σ).val.val <;> simp_all [A,B,Cc] <;> ring
  have obtainAt (i : ℕ) (h : Nat.Coprime i 13) : ∃ σ : G, (E σ).val.val=i%13 :=
    ⟨E.symm (ZMod.unitOfCoprime i h),by rw [E.apply_symm_apply]; simp⟩
  have orbit : Set.range (fun σ : G => σ A)={A,B,Cc} := by
    ext x; constructor
    · rintro ⟨σ,rfl⟩; change σ A ∈ _; rw [table]; split
      · exact Set.mem_insert _ _
      · split <;> simp
    · rintro (rfl|rfl|rfl)
      · obtain ⟨σ,h⟩ := obtainAt 1 (by decide); exact ⟨σ,by change σ A=A; rw [table,h]; simp⟩
      · obtain ⟨σ,h⟩ := obtainAt 2 (by decide); exact ⟨σ,by change σ A=B; rw [table,h]; simp⟩
      · obtain ⟨σ,h⟩ := obtainAt 4 (by decide); exact ⟨σ,by change σ A=Cc; rw [table,h]; simp⟩
  have zd : (minpoly ℚ z).natDegree=12 := by
    rw [←hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (by decide : 0<13)),
      natDegree_cyclotomic]; decide
  have zn := hz.ne_zero (by decide : 13≠0)
  have sep : A≠B ∧ A≠Cc := by
    constructor
    · intro e; let g : ℚ[X] := 1+X^4+X^7+X^11-X-X^2-X^9-X^10
      have he : aeval z g=0 := by
        apply mul_left_cancel₀ zn; rw [mul_zero]
        simp only [g,map_add,map_pow,map_sub,map_one,aeval_X]
        dsimp [A,B] at e; linear_combination e
      have dn : g.natDegree=11 := by dsimp [g]; compute_degree!
      have le := natDegree_le_of_dvd (minpoly.dvd ℚ z he)
        (ne_zero_of_natDegree_gt (by omega : 0<g.natDegree)); omega
    · intro e; let g : ℚ[X] := 1+X^4+X^7+X^11-X^3-X^5-X^6-X^8
      have he : aeval z g=0 := by
        apply mul_left_cancel₀ zn; rw [mul_zero]
        simp only [g,map_add,map_pow,map_sub,map_one,aeval_X]
        dsimp [A,Cc] at e; linear_combination e
      have dn : g.natDegree=11 := by dsimp [g]; compute_degree!
      have le := natDegree_le_of_dvd (minpoly.dvd ℚ z he)
        (ne_zero_of_natDegree_gt (by omega : 0<g.natDegree)); omega
  refine ⟨m,orbit,?_⟩; intro σ
  have h := (E σ).val.val_lt; have n := (ZMod.val_ne_zero _).mpr (E σ).ne_zero
  have H := autEquivPow_apply_of_pow_eq_one L (cyclotomic.irreducible_rat (by decide : 0<13))
      σ hz.pow_eq_one
  rw [table,H]; change (_ = A ↔ z^(E σ).val.val ∈ _)
  have powers (j k : ℕ) : z^j=z^k ↔ j%13=k%13 := by
    rw [(isOfFinOrder_iff_pow_eq_one.mpr ⟨13,by decide,hz.pow_eq_one⟩).pow_eq_pow_iff_modEq,
      ←hz.eq_orderOf]; rfl
  change _ ↔ z^(E σ).val.val=z ∨ z^(E σ).val.val=z^5 ∨ z^(E σ).val.val=z^8 ∨ z^(E σ).val.val=z^12
  rw [show (z^(E σ).val.val=z) ↔ (E σ).val.val%13=1 by
    simpa only [pow_one] using powers (E σ).val.val 1,powers,powers,powers]
  interval_cases k : (E σ).val.val <;> norm_num [Ne.symm sep.1,Ne.symm sep.2]

end IsPrimitiveRoot
