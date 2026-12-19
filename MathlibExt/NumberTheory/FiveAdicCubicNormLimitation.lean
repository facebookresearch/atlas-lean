/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LocalRing.ResidueField.AdjoinRootLift
public import Mathlib.RingTheory.QuadraticAlgebra
public import Mathlib.Algebra.QuadraticAlgebra.Integral
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# Norm limitation for the five-adic radical cubic and its normal closure

## References

* J. S. Milne, *Class Field Theory*, III, Theorem 3.5.
-/
namespace Padic
open Polynomial AdjoinRoot Module IntermediateField
open scoped IntermediateField Polynomial
local instance cubicNormFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev K :=
  ℚ_[5]

private abbrev O :=
  ℤ_[5]

private abbrev E :=
  QuadraticAlgebra K (-1) (-1)

private lemma noQuad (r : K) : r ^ 2 ≠ (-1) + (-1) * r := by
  intro hr; let f : O[X] := X ^ 2 + X + 1
  have mon : f.Monic := by dsimp only [f]; monicity; decide
  have int : IsIntegral O r := ⟨f, mon, by simp [f]; linear_combination hr⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral int
  have ea : a ^ 2 + a + 1 = 0 := by
    apply PadicInt.coe_inj.mp; push_cast
    change (a : K) = r at ha; rw [ha]; linear_combination hr
  exact
    (by decide : ∀ v : ZMod 5, v ^ 2 + v + 1 ≠ 0) (PadicInt.toZMod a)
      (by simpa using congrArg (PadicInt.toZMod (p := 5)) ea)

local instance cubicNormQuadraticRoot : Fact (∀ r : K, r ^ 2 ≠ (-1) + (-1) * r) :=
  ⟨noQuad⟩

private lemma dimE : finrank K E = 2 := by
  rw [finrank_eq_card_basis (QuadraticAlgebra.basis ..), Fintype.card_fin]

private lemma vFive : (5 : K).valuation = 1 :=
  Padic.valuation_p

private noncomputable abbrev p (F : Type*) [Field F] : F[X] :=
  X ^ 3 - C 5

private lemma noCube (x : K) : x ^ 3 ≠ 5 := by
  intro e
  have v := congrArg Padic.valuation e; rw [Padic.valuation_pow, vFive] at v; omega

private lemma noECube (x : E) : x ^ 3 ≠ 5 := by
  intro e; have h := congrArg (Algebra.norm K) e
  rw [map_pow,
    show Algebra.norm K (5 : E) = (5 : K) ^ finrank K E from
      Algebra.norm_natCast K (S := E) 5,
    dimE] at h
  have v := congrArg Padic.valuation h
  rw [Padic.valuation_pow, Padic.valuation_pow, vFive] at v; omega

private lemma irr {F : Type*} [Field F] (h : ∀ x : F, x ^ 3 ≠ 5) : Irreducible (p F) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 3); exact h

local instance cubicNormClosurePolynomial : Fact (Irreducible (p E)) :=
  ⟨irr noECube⟩

private abbrev M :=
  AdjoinRoot (p E)

private noncomputable abbrev α : M :=
  root (p E)

private noncomputable abbrev z : E :=
  QuadraticAlgebra.omega

private noncomputable abbrev ζ : M :=
  algebraMap E M z

private lemma ap : α ^ 3 = 5 := by
  have h := AdjoinRoot.eval₂_root (p E)
  have nn : AdjoinRoot.of (p E) (5 : E) = 5 := map_ofNat _ 5; change α ^ 3 = 5
  apply sub_eq_zero.mp
  simpa only [p, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, nn, p] using h

private lemma dimRel : finrank E M = 3 := by
  rw [(AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero (by decide : 0 < 3) (5 : E))).finrank,
    AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]

private lemma dimM : finrank K M = 6 := by rw [← finrank_mul_finrank K E M, dimRel, dimE]

local instance cubicNormFiniteOverFive : FiniteDimensional K M :=
  .of_finrank_pos (by rw [dimM]; decide)

local instance cubicNormCharZero : CharZero M :=
  charZero_of_injective_algebraMap (algebraMap K M).injective

private lemma mapFive : algebraMap K M 5 = 5 :=
  map_ofNat _ 5

private lemma EN (a b : K) : Algebra.norm K (⟨a, b⟩ : E) = a ^ 2 - a * b + b ^ 2 := by
  rw [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]; dsimp; ring

private lemma unitRes {u : O} : IsUnit u ↔ PadicInt.toZMod u ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]; rfl

private lemma small {a : O} (h : PadicInt.toZMod a = 0) : ‖a‖ < 1 := by
  apply lt_of_le_of_ne (PadicInt.norm_le_one a); intro e
  exact (unitRes.mp (PadicInt.isUnit_iff.mpr e)) h

private lemma coeffRoot (f : O[X]) (a : O) (h : PadicInt.toZMod (f.eval a) = 0)
    (hd : PadicInt.toZMod (f.derivative.eval a) ≠ 0) : ∃ x : O, f.eval x = 0 := by
  have hnorm := PadicInt.isUnit_iff.mp (unitRes.mpr hd); have hs := small h
  obtain ⟨u, hu, _⟩ :=
    hensels_lemma (F := f) (a := a) (by simpa [aeval_def, hnorm] using hs)
  exact ⟨u, by simpa [aeval_def] using hu⟩

private lemma cubeUnit (u : Oˣ) : ∃ v : Oˣ, v ^ 3 = u := by
  obtain ⟨a, h, hd⟩ :=
    (by decide +kernel : ∀ e : ZMod 5, e ≠ 0 → ∃ a : ZMod 5, a ^ 3 = e ∧ 3 * a ^ 2 ≠ 0)
      (PadicInt.toZMod u.val) (unitRes.mp u.isUnit)
  let f : O[X] := X ^ 3 - C u.val; let A : O := a.val
  have red : PadicInt.toZMod A = a := by simp [A]
  have de : f.derivative.eval A = 3 * A ^ 2 := by
    simp only [f, derivative_sub, derivative_pow, derivative_C, sub_zero, eval_mul,
      eval_pow, eval_X]
    norm_num
  obtain ⟨x, hx⟩ :=
    coeffRoot f A (by simp [f, red, h])
      (by rw [de, map_mul, map_ofNat, map_pow, red]; exact hd)
  have ex : x ^ 3 = u.val := by simpa [f, sub_eq_zero] using hx
  have ux := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (ex ▸ u.isUnit : IsUnit (x ^ 3))
  exact ⟨ux.unit, Units.ext ex⟩

private lemma normUnit (u : Oˣ) : ∃ z : E, Algebra.norm K z = (u.val : K) := by
  obtain ⟨a, b, h, hd⟩ :=
    (by decide +kernel :
        ∀ e : ZMod 5, e ≠ 0 → ∃ a b : ZMod 5, a ^ 2 - a * b + b ^ 2 = e ∧ 2 * a - b ≠ 0)
      (PadicInt.toZMod u.val) (unitRes.mp u.isUnit)
  let A : O := a.val; let B : O := b.val
  let f : O[X] := X ^ 2 - X * C B + C (B ^ 2 - u.val)
  have ha : PadicInt.toZMod A = a := by simp [A]
  have hb : PadicInt.toZMod B = b := by simp [B]
  have de : f.derivative.eval A = 2 * A - B := by
    simp only [f, derivative_add, derivative_sub, derivative_pow, derivative_X,
      derivative_C, derivative_mul, eval_add, eval_sub, eval_mul, eval_C, eval_X,
      eval_pow, eval_zero, eval_one]
    ring
  obtain ⟨x, hx⟩ :=
    coeffRoot f A (by simp [f, ha, hb]; linear_combination h)
      (by rw [de, map_sub, map_mul, map_ofNat, ha, hb]; exact hd)
  have eq : x ^ 2 - x * B + B ^ 2 = u.val := by simp [f] at hx; linear_combination hx
  refine ⟨⟨x, B⟩, ?_⟩; rw [EN]
  simpa only [map_pow, map_sub, map_mul, map_add, PadicInt.algebraMap_apply] using
    congrArg (algebraMap O K) eq

private lemma vunit {u : O} (h : IsUnit u) : (u : K).valuation = 0 := by
  have ne : (u : K) ≠ 0 := PadicInt.coe_ne_zero.mpr h.ne_zero
  have H := Padic.norm_eq_zpow_neg_valuation ne
  rw [show ‖(u : K)‖ = 1 from PadicInt.isUnit_iff.mp h] at H
  exact
    neg_eq_zero.mp
      ((zpow_right_injective₀ (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≠ 1))
        (by simpa using H.symm : (5 : ℝ) ^ (-(u : K).valuation) = (5 : ℝ) ^ (0 : ℤ)))

private lemma parityAux (a b : K) (ne : a ≠ 0) (h : ‖b‖ ≤ ‖a‖) :
    Even (a ^ 2 - a * b + b ^ 2).valuation := by
  let t : O :=
    ⟨b / a, by
      change ‖b / a‖ ≤ 1; rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr ne)).mpr h⟩
  let d := 1 - t + t ^ 2
  have ud : IsUnit d :=
    unitRes.mpr
      (by
        dsimp only [d]; simp only [map_add, map_sub, map_pow, map_one]
        exact (by decide +kernel : ∀ v : ZMod 5, 1 - v + v ^ 2 ≠ 0) _)
  have eq : a ^ 2 - a * b + b ^ 2 = a ^ 2 * (d : K) := by
    dsimp only [d]; push_cast
    change _ = a ^ 2 * (1 - b / a + (b / a) ^ 2); field_simp
  rw [eq, Padic.valuation_mul (pow_ne_zero _ ne) (PadicInt.coe_ne_zero.mpr ud.ne_zero),
    vunit ud, add_zero, Padic.valuation_pow]
  exact ⟨a.valuation, by ring⟩

private lemma parity (z : E) : Even (Algebra.norm K z).valuation := by
  obtain ⟨a, b⟩ := z; rw [EN]; by_cases h : a = 0 ∧ b = 0
  · rw [h.1, h.2]; simp
  rcases le_total ‖a‖ ‖b‖ with le | le
  · rw [show a ^ 2 - a * b + b ^ 2 = b ^ 2 - b * a + a ^ 2 by
    ring]
    exact
      parityAux _ _
        (by intro hb; rw [hb, norm_zero] at le; exact h ⟨norm_le_zero_iff.mp le, hb⟩) le
  · exact
      parityAux _ _
        (by intro ha; rw [ha, norm_zero] at le; exact h ⟨ha, norm_le_zero_iff.mp le⟩) le

private noncomputable abbrev L :=
  K⟮α⟯

private noncomputable abbrev qEmb : E →ₐ[K] M :=
  IsScalarTower.toAlgHom K E M

private noncomputable abbrev B :=
  qEmb.fieldRange

private noncomputable abbrev eB : E ≃ₐ[K] B :=
  AlgEquiv.ofInjectiveField qEmb

private lemma dimB : finrank K B = 2 :=
  eB.toLinearEquiv.finrank_eq.symm.trans dimE

private lemma minA : minpoly K α = p K :=
  (minpoly.eq_of_irreducible_of_monic (irr noCube) (by simp [p, ap, mapFive])
      (monic_X_pow_sub_C _ (by decide))).symm

private lemma dimL : finrank K L = 3 := by
  rw [adjoin.finrank (Algebra.IsIntegral.isIntegral α), minA, natDegree_X_pow_sub_C]

private lemma pinv : IsPrimitiveRoot z 3 := by
  classical
  apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 3)
  · rw [mem_nthRootsFinset (by decide : 0 < 3)]
    change (QuadraticAlgebra.omega : E) ^ 3 = 1
    ext <;> norm_num [pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> rfl
  · intro e; have h := congrArg QuadraticAlgebra.im e; change (1 : K) = 0 at h
    exact one_ne_zero h

private lemma prim : IsPrimitiveRoot ζ 3 :=
  pinv.map_of_injective (algebraMap E M).injective

private lemma aNe : α ≠ 0 := by
  intro h
  have e := ap
  rw [h, zero_pow (by decide)] at e
  norm_num at e

private lemma inB {D : IntermediateField K M} (az : ζ ∈ D) : B ≤ D := by
  intro x hx; obtain ⟨⟨a, b⟩, rfl⟩ := hx
  have eq : qEmb (⟨a, b⟩ : E) = algebraMap K M a + algebraMap K M b * ζ := by
    change algebraMap E M _ = _
    rw [show (⟨a, b⟩ : E) = algebraMap K E a + algebraMap K E b * z from by
        ext <;> simp [z],
      map_add, map_mul, ← IsScalarTower.algebraMap_apply K E M, ←
      IsScalarTower.algebraMap_apply K E M]
  change qEmb (⟨a, b⟩ : E) ∈ D; rw [eq]
  exact D.add_mem (D.algebraMap_mem _) (D.mul_mem (D.algebraMap_mem _) az)

private lemma gen {D : IntermediateField K M} (a : α ∈ D) (w : ζ ∈ D) : D = ⊤ := by
  have l : L ≤ D := adjoin_simple_le_iff.mpr a
  have dl := finrank_dvd_of_le_right l; have de := finrank_dvd_of_le_right (inB w)
  have dm := finrank_dvd_finrank_right K D M
  rw [dimL] at dl; rw [dimB] at de; rw [dimM] at dm
  apply eq_of_le_of_finrank_eq le_top; rw [finrank_top', dimM]
  have pos := finrank_pos (R := K) (M := D)
  have le := Nat.le_of_dvd (by decide : 0 < 6) dm; omega

private lemma rootIff (t : M) : t ∈ (p K).rootSet M ↔ t ^ 3 = 5 := by
  rw [Polynomial.mem_rootSet]
  simp [p, mapFive, sub_eq_zero, X_pow_sub_C_ne_zero (by decide : 0 < 3)]

private lemma rootAz : (α * ζ) ^ 3 = 5 := by rw [mul_pow, ap, prim.pow_eq_one, mul_one]

private lemma zz {D : IntermediateField K M} (a : α ∈ D) (az : α * ζ ∈ D) : ζ ∈ D := by
  simpa only [mul_div_cancel_left₀ _ aNe] using D.div_mem az a

private lemma split : (p K).IsSplittingField K M := by
  rw [isSplittingField_iff_intermediateField]; constructor
  · simpa [p, mapFive] using X_pow_sub_C_splits_of_isPrimitiveRoot prim ap
  · let D := adjoin K ((p K).rootSet M)
    have a : α ∈ D := subset_adjoin K _ ((rootIff α).mpr ap)
    have az : α * ζ ∈ D := subset_adjoin K _ ((rootIff _).mpr rootAz)
    exact gen a (zz a az)

private lemma nonNormal : ¬Normal K L := by
  intro h
  let a : L := ⟨α, mem_adjoin_simple_self K α⟩
  have mi : minpoly K a = p K :=
    (minpoly.eq_of_irreducible_of_monic (irr noCube)
        (by apply Subtype.ext; simpa [p, a, sub_eq_zero, mapFive] using ap)
        (monic_X_pow_sub_C _ (by decide))).symm
  have sp := h.splits a; rw [mi] at sp
  have mi' : minpoly K (α * ζ) = p K :=
    (minpoly.eq_of_irreducible_of_monic (irr noCube)
        (by simpa [p, sub_eq_zero, mapFive] using rootAz)
        (monic_X_pow_sub_C _ (by decide))).symm
  rw [← mi'] at sp
  have az :=
    (Algebra.IsIntegral.isIntegral (R := K)
          (α * ζ)).mem_intermediateField_of_minpoly_splits
      sp
  have dv := finrank_dvd_of_le_right (inB (zz (D := L) (mem_adjoin_simple_self K α) az))
  rw [dimB, dimL] at dv; norm_num at dv

private lemma abMax (D : IntermediateField K M) [IsAbelianGalois K D] : D ≤ B := by
  have qExt : Algebra.IsQuadraticExtension K B := ⟨dimB⟩
  have abB : IsAbelianGalois K B := IsAbelianGalois.of_isCyclic K B
  let J := D ⊔ B; have jAb : IsAbelianGalois K J := IsAbelianGalois.sup D B
  have bl : B ≤ J := le_sup_right; have dv := finrank_dvd_of_le_right bl; rw [dimB] at dv
  have md := finrank_dvd_finrank_right K J M; rw [dimM] at md
  have ord : finrank K J = 2 ∨ finrank K J = 6 := by
    have pos := finrank_pos (R := K) (M := J)
    have le := Nat.le_of_dvd (by decide : 0 < 6) md
    interval_cases s : finrank K J <;> norm_num [s] at *
  rcases ord with eq | eq
  · have h := eq_of_le_of_finrank_eq bl (dimB.trans eq.symm); exact le_sup_left.trans h.ge
  · have eqt : J = ⊤ := eq_of_le_of_finrank_eq le_top (by rw [eq, finrank_top', dimM])
    have h :=
      IsAbelianGalois.of_algHom
        (IntermediateField.inclusion (show L ≤ J by rw [eqt]; exact le_top)) (K := K)
    exact (nonNormal h.toIsGalois.to_normal).elim

private lemma abMin (D : IntermediateField K M) (hD : D ≤ L) [IsAbelianGalois K D] :
    D = ⊥ := by
  have l := finrank_dvd_of_le_right hD; have b := finrank_dvd_of_le_right (abMax D)
  rw [dimL] at l; rw [dimB] at b
  exact finrank_eq_one_iff.mp (Nat.dvd_one.mp (by simpa using Nat.dvd_gcd l b))

private lemma S3 : Nonempty (Gal(M/K) ≃* Equiv.Perm (Fin 3)) := by
  classical
  have cubicNormSplit : (p K).IsSplittingField K M := split
  have sep := (irr noCube).separable
  have cubicNormGalois : IsGalois K M := IsGalois.of_separable_splitting_field sep
  have cubicsplit : Fact (((p K).map (algebraMap K M)).Splits) := ⟨split.splits'⟩
  let e : Gal(M/K) ≃* (p K).Gal := (IsSplittingField.algEquiv M (p K)).autCongr
  let perm := Polynomial.Gal.galActionHom (p K) M
  have card : Fintype.card ((p K).rootSet M) = 3 :=
    ((p K).card_rootSet_eq_natDegree sep split.splits').trans (natDegree_X_pow_sub_C ..)
  have eq : Nat.card (p K).Gal = Nat.card (Equiv.Perm ((p K).rootSet M)) := by
    rw [← Nat.card_congr e.toEquiv, IsGalois.card_aut_eq_finrank, dimM, Nat.card_perm,
      Nat.card_eq_fintype_card, card]
    decide
  exact
    ⟨(e.trans
            (MulEquiv.ofBijective perm
              ((Nat.bijective_iff_injective_and_card _).mpr
                ⟨Polynomial.Gal.galActionHom_injective _ _, eq⟩))).trans
        (Fintype.equivFinOfCardEq card).permCongrHom⟩

private lemma nA : Algebra.norm K (IntermediateField.AdjoinSimple.gen K α) = 5 := by
  have ia : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  let pb := adjoin.powerBasis ia
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  have e : minpoly K pb.gen = p K :=
    (minpoly.algHom_eq L.val L.val.injective pb.gen).symm.trans minA
  change Algebra.norm K pb.gen = 5; rw [h, e]
  norm_num [p, pb, minA, natDegree_X_pow_sub_C]

private lemma nAM : Algebra.norm K α = 5 ^ 2 := by
  rw [← Algebra.norm_norm (S := E)]
  have h : Algebra.norm E α = 5 := by
    change Algebra.norm E (root (X ^ 3 - C (5 : E))) = 5
    rw [norm_root_X_pow_sub_C (by decide : 3 ≠ 0)]; ring
  rw [h,
    show Algebra.norm K (5 : E) = (5 : K) ^ finrank K E from Algebra.norm_natCast K 5,
    dimE]

private lemma decompose (x : Kˣ) :
    ∃ u : Oˣ, x.val = (u.val : K) * (5 : K) ^ x.val.valuation := by
  let t := x.val * (5 : K) ^ (-x.val.valuation)
  have hn : t ≠ 0 := mul_ne_zero x.ne_zero (zpow_ne_zero _ (by norm_num))
  have hv : t.valuation = 0 := by
    dsimp only [t]
    rw [Padic.valuation_mul x.ne_zero (zpow_ne_zero _ (by norm_num)),
      Padic.valuation_zpow, vFive]
    ring
  let u :=
    PadicInt.mkUnits (u := t) (by rw [Padic.norm_eq_zpow_neg_valuation hn, hv]; simp)
  exact
    ⟨u, by
      change x.val = x.val * 5 ^ (-x.val.valuation) * 5 ^ x.val.valuation
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (5 : K) ≠ 0), neg_add_cancel, zpow_zero,
        mul_one]⟩

private noncomputable abbrev norms (F : Type*) [Field F] [Algebra K F] :=
  Units.map (Algebra.norm K (S := F))

private lemma witness {F : Type*} [Field F] [Algebra K F] [FiniteDimensional K F] (x : Kˣ)
    (v : F) (h : Algebra.norm K v = x.val) : x ∈ Set.range (norms F) := by
  have nv : v ≠ 0 := by rintro rfl; rw [Algebra.norm_zero] at h; exact x.ne_zero h.symm
  exact ⟨Units.mk0 v nv, Units.ext h⟩

private lemma Ln : Function.Surjective (norms L) := by
  intro x; obtain ⟨u, hu⟩ := decompose x; obtain ⟨v, hv⟩ := cubeUnit u
  have eq : (v.val : K) ^ 3 = (u.val : K) := by
    have h := congrArg (fun a : Oˣ => algebraMap O K a.val) hv
    simpa [PadicInt.algebraMap_apply] using h
  apply
    witness x
      ((algebraMap K L (v.val : K)) *
        IntermediateField.AdjoinSimple.gen K α ^ x.val.valuation)
  rw [map_mul, Algebra.norm_algebraMap, dimL, eq, Algebra.norm_zpow, nA, ← hu]

private lemma Mn (x : Kˣ) : x ∈ Set.range (norms M) ↔ Even x.val.valuation := by
  constructor
  · rintro ⟨u, rfl⟩; change Even (Algebra.norm K u.val).valuation
    rw [← Algebra.norm_norm (S := E)]; exact parity _
  · rintro ⟨m, hm⟩; obtain ⟨u, hu⟩ := decompose x; obtain ⟨v, hv⟩ := cubeUnit u
    obtain ⟨w, hw⟩ := normUnit v
    have eq : (v.val : K) ^ 3 = (u.val : K) := by
      have h := congrArg (fun a : Oˣ => algebraMap O K a.val) hv
      simpa [PadicInt.algebraMap_apply] using h
    apply witness x (algebraMap E M w * α ^ m)
    rw [map_mul, Algebra.norm_zpow, nAM, ←
      Algebra.norm_norm (R := K) (S := E) (a := algebraMap E M w),
      Algebra.norm_algebraMap, dimRel, map_pow, hw, eq, hu, hm]
    congr 1; rw [zpow_add₀ (by norm_num : (5 : K) ≠ 0), sq, mul_zpow]

private lemma Bn : Set.range (norms B) = Set.range (norms M) := by
  ext x; constructor
  · rintro ⟨u, rfl⟩; apply (Mn _).mpr; let y := eB.symm u.val
    have ex := Algebra.norm_eq_of_algEquiv eB y
    rw [show eB y = u.val from eB.apply_symm_apply _] at ex
    change Even (Algebra.norm K u.val).valuation; rw [ex]; exact parity _
  · rintro ⟨u, rfl⟩; apply witness _ (eB (Algebra.norm E u.val))
    rw [Algebra.norm_eq_of_algEquiv, Algebra.norm_norm]; rfl

private lemma zfield : K⟮ζ⟯ = B :=
  le_antisymm (adjoin_simple_le_iff.mpr ⟨z, rfl⟩) (inB (mem_adjoin_simple_self K ζ))

private noncomputable abbrev quad (R : Type*) [CommRing R] : R[X] :=
  X ^ 2 + X + 1

private lemma qDeg (R : Type*) [CommRing R] [Nontrivial R] : (quad R).natDegree = 2 := by
  dsimp only [quad]; compute_degree; exact one_ne_zero

private lemma qMon (R : Type*) [CommRing R] [Nontrivial R] : (quad R).Monic := by
  dsimp only [quad]; monicity; decide

private lemma qIrr {R : Type*} [Field R] (h : ∀ x : R, x ^ 2 + x + 1 ≠ 0) :
    Irreducible (quad R) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [qDeg]; decide
  · intro x hx; exact h x (by simpa [quad] using hx.eq_zero)

private lemma minZ : minpoly K ζ = quad K := by
  apply Eq.symm
  apply
    minpoly.eq_of_irreducible_of_monic
      (qIrr (fun x h => noQuad x (by linear_combination h))) _ (qMon K)
  have e : z ^ 2 + z + 1 = 0 := by
    change (QuadraticAlgebra.omega : E) ^ 2 + QuadraticAlgebra.omega + 1 = 0
    ext <;> norm_num [pow_two]
    · change (-1 : K) + 1 = 0; ring
    · rfl
  simpa [quad, ζ] using congrArg (algebraMap E M) e

private lemma unram :
    let R := AdjoinRoot (quad O)
    ∃ (_ : IsDomain R) (_ : IsDiscreteValuationRing R) (_ : IsLocalHom (algebraMap O R)),
      IsLocalRing.maximalIdeal R = (IsLocalRing.maximalIdeal O).map (algebraMap O R) ∧
        finrank (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField R) = 2 := by
  intro R
  have hi : Irreducible ((quad O).map (IsLocalRing.residue O)) := by
    rw [show (quad O).map (IsLocalRing.residue O) = quad (IsLocalRing.ResidueField O) from
        by simp [quad]]
    apply qIrr; intro x h; have e := congrArg (PadicInt.residueField (p := 5)) h
    exact (by decide : ∀ y : ZMod 5, y ^ 2 + y + 1 ≠ 0) _ (by simpa using e)
  have ir : Irreducible (quad O) :=
    Monic.irreducible_of_irreducible_map (IsLocalRing.residue O) _ (qMon O) hi
  let dom : IsDomain R := AdjoinRoot.isDomain_of_prime ir.prime
  let lr : IsLocalRing R :=
    DVRResidue.adjoinRoot_isLocalRing_of_monic_of_irreducible_map (qMon O) hi
  let dv :=
    DVRResidue.adjoinRoot_isDiscreteValuationRing_of_monic_of_irreducible_map (qMon O) hi
  let loc : IsLocalHom (algebraMap O R) :=
    DVRResidue.adjoinRoot_isLocalHom_of_irreducible_map hi
  let e := DVRResidue.residueFieldAlgEquivAdjoinRootOfMapEq (g := quad O) _ hi rfl
  refine
    ⟨dom, dv, loc, DVRResidue.maximalIdeal_adjoinRoot_eq_map hi,
      e.toLinearEquiv.finrank_eq.trans ?_⟩
  rw [(AdjoinRoot.powerBasis' ((qMon O).map _)).finrank, AdjoinRoot.powerBasis'_dim,
    (qMon O).natDegree_map, qDeg]

/-- **The five-adic radical cubic and its normal closure have different norm groups.**
For α³=5 the nonnormal cubic has all nonzero five-adic numbers as norms. Its splitting
field has symmetric group of degree three and its norms have precisely the even valuations.
Its largest abelian subfield is generated by a primitive cube root of unity; the defining
quadratic stays irreducible modulo five.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), v4.03, III, Theorem 3.5, pp. 108–109, states norm limitation for finite extensions of local fields. The two explicit fields, their norm images and the witnesses are derived here.
-/
public theorem five_adic_nongalois_cubic_and_splitting_field_norm_groups :
    letI cubicNormBasePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
    let K := ℚ_[5]
    let f : K[X] := X ^ 3 - C 5
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (a w : F),
      let A := K⟮a⟯
      let B := K⟮w⟯
      a ^ 3 = 5 ∧
        IsPrimitiveRoot w 3 ∧
          f.IsSplittingField K F ∧
            finrank K A = 3 ∧
              ¬Normal K A ∧
                finrank K F = 6 ∧
                  Nonempty (Gal(F/K) ≃* Equiv.Perm (Fin 3)) ∧
                    finrank K B = 2 ∧
                      minpoly K w = X ^ 2 + X + 1 ∧
                        Irreducible (X ^ 2 + X + 1 : (ZMod 5)[X]) ∧
                          (let R := AdjoinRoot (X ^ 2 + X + 1 : ℤ_[5][X])
                            ∃ (_ : IsDomain R) (_ : IsDiscreteValuationRing R) (_ :
                              IsLocalHom (algebraMap ℤ_[5] R)),
                              IsLocalRing.maximalIdeal R =
                                  (IsLocalRing.maximalIdeal ℤ_[5]).map
                                    (algebraMap ℤ_[5] R) ∧
                                finrank (IsLocalRing.ResidueField ℤ_[5])
                                    (IsLocalRing.ResidueField R) =
                                  2) ∧
                            IsAbelianGalois K B ∧
                              (∀ D : IntermediateField K F, IsAbelianGalois K D → D ≤ B) ∧
                                (∀ D : IntermediateField K F,
                                    D ≤ A → IsAbelianGalois K D → D = ⊥) ∧
                                  Function.Surjective
                                      (Units.map (Algebra.norm K (S := A))) ∧
                                    (∀ x : Kˣ,
                                        x ∈
                                            Set.range
                                              (Units.map (Algebra.norm K (S := F))) ↔
                                          Even x.val.valuation) ∧
                                      Set.range (Units.map (Algebra.norm K (S := B))) =
                                        Set.range (Units.map (Algebra.norm K (S := F))) := by
  refine
    ⟨M, inferInstance, inferInstance, α, ζ, ap, prim, split, dimL, nonNormal, dimM, S3,
      ?_, minZ, qIrr (by decide +kernel : ∀ x : ZMod 5, x ^ 2 + x + 1 ≠ 0), unram, ?_, ?_,
      abMin, Ln, Mn, ?_⟩
  · rw [zfield]; exact dimB
  · rw [zfield]; have qExt : Algebra.IsQuadraticExtension K B := ⟨dimB⟩
    exact IsAbelianGalois.of_isCyclic K B
  · intro D hd; rw [zfield]; exact abMax D
  · rw [zfield]; exact Bn


end Padic
