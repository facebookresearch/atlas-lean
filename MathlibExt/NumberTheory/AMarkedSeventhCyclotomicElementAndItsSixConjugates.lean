/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-! # A primitive element with six conjugates at cyclotomic level seven -/

namespace MetaMathlibExt
open Polynomial IntermediateField IsCyclotomicExtension
private abbrev u {R : Type*} [Ring R] (z : R) := 4*z^5-11*z+9
private abbrev p {R : Type*} [Ring R] (t : R) :=
  t^6-61*t^5+1579*t^4-25745*t^3+300113*t^2-2266659*t+10351153
private noncomputable abbrev invPoly : ℚ[X] :=
  (10730229571469701 - 1990997304757181*X + 169629251297448*X^2 - 13608136747640*X^3 +
    743824967644*X^4 - 16883930316*X^5) * C (1/7213400076500267)
private lemma equations {K : Type*} [Field K] [CharZero K] (z : K) (h : IsPrimitiveRoot z 7) :
    aeval (u z) invPoly=z ∧ p (u z)=0 := by
  have E := h.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at E
  constructor
  · dsimp only [invPoly]; simp only [map_mul,aeval_C,eq_ratCast]
    simp only [map_add,map_sub,map_ofNat,map_pow,aeval_X,map_mul]
    dsimp [u]; norm_num; linear_combination (norm := ring) (
      514147906201600 - 804898848794624*z + 5206332549876976*z^2 - 4241534632822256*z^3 -
      907598692230912*z^4 + 435398621306880*z^5 - 3776815345198720*z^6 +
      3353792375722624*z^7 + 270136712827904*z^8 - 77331514736640*z^9 +
      1352412104429056*z^10 - 1290202419027456*z^11 - 17289144643584*z^12 +
      4083685523456*z^13 - 241809424372736*z^14 + 237725738849280*z^15 +
      17289144643584*z^18 - 17289144643584*z^19)/7213400076500267*E
  · dsimp [p,u]; linear_combination (norm := ring) (
      2781541 - 987364*z + 1365980*z^2 + 1805804*z^3 - 4248552*z^4 - 242480*z^5 -
      1001664*z^6 - 2109136*z^7 + 3386544*z^8 + 359744*z^9 + 408192*z^10 + 1168768*z^11 -
      1643264*z^12 - 80128*z^13 - 86016*z^14 - 366080*z^15 + 460544*z^16 + 4096*z^17 +
      7168*z^18 + 60416*z^19 - 67584*z^20 - 4096*z^23 + 4096*z^24)*E

/-- **A marked element of the seventh cyclotomic field has six distinct rational conjugates.**
Let $K$ be a seventh cyclotomic field over $\mathbb Q$, let $\zeta\in K$ be a primitive seventh
root of unity and let $a=4\zeta^5-11\zeta+9$. Some $\mathbb Q$-automorphism of $K$ sends $\zeta$ to
$\zeta^2$ and $a$ to $4\zeta^3-11\zeta^2+9$. Moreover $\mathbb Q(a)=K$, the images of $a$ under the
automorphisms of $K$ are exactly the six distinct values $4\zeta^{5j}-11\zeta^j+9$ for
$1\le j\le 6$, and the minimal polynomial of $a$ over $\mathbb Q$ is
$T^6-61T^5+1579T^4-25745T^3+300113T^2-2266659T+10351153$.

Source: K. Conrad, [*Cyclotomic extensions*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf),
Example 2.2, p. 3. The full orbit, primitive-element certificate and sextic are derived here. -/
public theorem a_marked_seventh_cyclotomic_element_and_its_six_conjugates
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {7} ℚ K]
    (z : K) (h : IsPrimitiveRoot z 7) :
    let a := 4*z^5-11*z+9
    (∃ σ : K ≃ₐ[ℚ] K, σ z=z^2 ∧ σ a=4*z^3-11*z^2+9) ∧ ℚ⟮a⟯=⊤ ∧
    minpoly ℚ a=X^6-61*X^5+1579*X^4-25745*X^3+300113*X^2-2266659*X+10351153 ∧
    Set.range (fun σ : K ≃ₐ[ℚ] K ↦ σ a)=Set.range (fun j : (ZMod 7)ˣ ↦
      4*(z^(j.val.val))^5-11*z^(j.val.val)+9) ∧
    (Set.range (fun σ : K ≃ₐ[ℚ] K ↦ σ a)).ncard=6 := by
  let ir := cyclotomic.irreducible_rat (by decide : 0<7)
  let gal := autEquivPow K ir
  let _ : FiniteDimensional ℚ K := (h.powerBasis ℚ).finite
  have spec (σ : K ≃ₐ[ℚ] K) : σ z=z^(gal σ).val.val := autEquivPow_apply_of_pow_eq_one K ir σ
    h.pow_eq_one
  have mapU (σ : K ≃ₐ[ℚ] K) : σ (u z)=u (z^(gal σ).val.val) := by
    simp only [u,map_add,map_sub,map_mul,map_pow,map_ofNat,spec]
  obtain ⟨recover,ann⟩ := equations z h
  have gen : Algebra.adjoin ℚ {u z}=⊤ := by
    apply top_unique; rw [← adjoin_primitive_root_eq_top (A:=ℚ) h]; apply Algebra.adjoin_le
    rintro _ (rfl : _=z); rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨invPoly,recover⟩
  have top : ℚ⟮u z⟯=⊤ := by
    apply IntermediateField.toSubalgebra_injective; rw [adjoin_toSubalgebra_of_isAlgebraic,gen]
    · rfl
    · intro x _; exact Algebra.IsAlgebraic.isAlgebraic x
  have inj : Function.Injective (fun σ : K ≃ₐ[ℚ] K ↦ σ (u z)) := by
    intro σ τ eq; apply AlgEquiv.ext; intro w; exact AlgHom.congr_fun
      (AlgHom.ext_of_adjoin_eq_top gen (φ₁:=σ.toAlgHom) (φ₂:=τ.toAlgHom) (by
        rintro _ (rfl : _=u z); exact eq)) w
  refine ⟨?_,top,?_,?_,?_⟩
  · let j := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 7); let σ := gal.symm j
    have H : (gal σ).val.val=2 := by rw [show gal σ=j from gal.apply_symm_apply _]; decide
    refine ⟨σ,(spec σ).trans (H ▸ rfl),?_⟩; rw [mapU,H]; dsimp [u]
    have E : (z^2)^5=z^3 := by calc
      _ = z^7*z^3 := by ring
      _ = _ := by rw [h.pow_eq_one,one_mul]
    rw [E]
  · have M : (minpoly ℚ (u z)).natDegree=6 := by
      rw [← adjoin.finrank (Algebra.IsIntegral.isIntegral _),top,finrank_top',
        IsCyclotomicExtension.finrank K ir]; decide
    change minpoly ℚ (u z)=p X
    symm; apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    · dsimp [p]; monicity!
    · apply minpoly.dvd; simpa only [p,map_sub,map_add,map_mul,map_pow,map_ofNat,aeval_X] using ann
    · rw [M]; dsimp [p]; compute_degree
  · ext x; constructor
    · rintro ⟨σ,rfl⟩; exact ⟨gal σ,(mapU σ).symm⟩
    · rintro ⟨j,rfl⟩; refine ⟨gal.symm j,?_⟩; change gal.symm j (u z)=_
      rw [mapU,gal.apply_symm_apply]
  · rw [Set.ncard_range_of_injective inj,Nat.card_congr gal.toEquiv,Nat.card_eq_fintype_card]
    decide +kernel

end MetaMathlibExt
