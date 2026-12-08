/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.RingTheory.AugmentedWeilAlgebra.Pushout
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

/-! In the subalgebra spanned by `1, t², t³` of `ℚ[t]/(t⁴)`, quotienting by `t²`
leaves `t³` nonzero. The original pushout kills it, since `t³ = t² * t`. -/

noncomputable section

open CategoryTheory Polynomial AugmentedWeilAlgebra
open scoped TensorProduct

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.PushoutMono

private abbrev polynomial : ℚ[X] := X ^ 4
private abbrev R := AdjoinRoot polynomial
private abbrev t : R := AdjoinRoot.root polynomial
private abbrev mk := AdjoinRoot.mkₐ polynomial

private theorem t4 : t ^ 4 = 0 := by
  change (mk X) ^ 4 = 0
  rw [← map_pow]
  exact AdjoinRoot.mk_self

private def aug : R →ₐ[ℚ] ℚ :=
  AdjoinRoot.liftAlgHom polynomial (AlgHom.id ℚ ℚ) 0 (by simp)

private theorem aug_mk (p : ℚ[X]) : aug (mk p) = p.coeff 0 := by
  change aug (AdjoinRoot.mk polynomial p) = _
  rw [aug, AdjoinRoot.liftAlgHom_mk, eval₂_at_zero]
  rfl

private theorem aug_t : aug t = 0 := by
  change aug (mk X) = 0
  rw [aug_mk, coeff_X_zero]

private theorem augKernel : RingHom.ker aug = Ideal.span {t} := by
  apply le_antisymm
  · intro x hx
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      change aug (mk p) = 0 at hx
      rw [aug_mk] at hx
      obtain ⟨q, hq⟩ := X_dvd_iff.mpr hx
      apply Ideal.mem_span_singleton.mpr
      exact ⟨mk q, by rw [hq]; exact map_mul mk X q⟩
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr aug_t)

private def B : AugmentedWeilAlgebra.{0} ℚ where
  carrier := CommAlgCat.of ℚ R
  augmentation := aug
  moduleFinite := Module.Finite.of_basis (AdjoinRoot.powerBasisAux' (monic_X_pow 4))
  order := 3
  augmentationKernel_pow_succ := by
    change RingHom.ker aug ^ 4 = ⊥
    rw [augKernel, Ideal.span_singleton_pow, t4]
    simp

private abbrev A : AugmentedWeilAlgebra.{0} ℚ := finiteSquareZero ℚ 2
private abbrev W : AugmentedWeilAlgebra.{0} ℚ := finiteSquareZero ℚ 1
private abbrev F : AugmentedWeilAlgebra.{0} ℚ ⥤ CommAlgCat.{0} ℚ := forgetToCommAlgCat
private def u : A.carrier := ULift.up (0, ![1, 0])
private def v : A.carrier := ULift.up (0, ![0, 1])

private def linearPart : (Fin 2 → ℚ) →ₗ[ℚ] R :=
  (LinearMap.proj 0).smulRight (t ^ 2) + (LinearMap.proj 1).smulRight (t ^ 3)

private theorem linearPart_mul (x y : Fin 2 → ℚ) : linearPart x * linearPart y = 0 := by
  change (x 0 • t ^ 2 + x 1 • t ^ 3) * (y 0 • t ^ 2 + y 1 • t ^ 3) = 0
  simp only [Algebra.smul_def]
  calc
    _ = t ^ 4 * ((algebraMap ℚ R (x 0) + algebraMap ℚ R (x 1) * t) *
        (algebraMap ℚ R (y 0) + algebraMap ℚ R (y 1) * t)) := by ring
    _ = 0 := by rw [t4, zero_mul]

private def includeAlg : A.carrier →ₐ[ℚ] R :=
  (TrivSqZeroExt.liftEquivOfComm ⟨linearPart, linearPart_mul⟩).comp ULift.algEquiv.toAlgHom

private def polynomialOf (a : A.carrier) : ℚ[X] :=
  Polynomial.C a.down.fst + Polynomial.C (a.down.snd 0) * X ^ 2 +
    Polynomial.C (a.down.snd 1) * X ^ 3

private theorem include_rep (a : A.carrier) :
    includeAlg a = AdjoinRoot.mk polynomial (polynomialOf a) := by
  change algebraMap ℚ R a.down.fst + (a.down.snd 0 • t ^ 2 + a.down.snd 1 • t ^ 3) = _
  simp only [polynomialOf, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    Algebra.smul_def, add_assoc]
  rfl

private theorem include_injective : Function.Injective includeAlg := by
  intro a b h
  rw [include_rep, include_rep] at h
  have hc := X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp h)
  have h0 := hc 0 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  simp only [polynomialOf, coeff_sub, coeff_add, coeff_C, coeff_C_mul_X_pow] at h0 h2 h3
  apply ULift.ext
  apply TrivSqZeroExt.ext
  · exact sub_eq_zero.mp (by simpa using h0)
  · funext i
    fin_cases i
    · exact sub_eq_zero.mp (by simpa using h2)
    · exact sub_eq_zero.mp (by simpa using h3)

private def f : A ⟶ B := homMk includeAlg (by
  apply AlgHom.ext
  intro a
  change aug (includeAlg a) = a.down.fst
  rw [include_rep]
  change aug (mk (polynomialOf a)) = _
  rw [aug_mk]
  simp [polynomialOf])

private theorem incl_u : includeAlg u = t ^ 2 := by
  change algebraMap ℚ R 0 + ((1 : ℚ) • t ^ 2 + (0 : ℚ) • t ^ 3) = _
  simp

private theorem incl_v : includeAlg v = t ^ 3 := by
  change algebraMap ℚ R 0 + ((0 : ℚ) • t ^ 2 + (1 : ℚ) • t ^ 3) = _
  simp

example : Mono f := by
  constructor
  intro D left right h
  apply AugmentedWeilAlgebra.hom_ext
  apply AlgHom.ext
  intro x
  apply include_injective
  exact DFunLike.congr_fun (congrArg (fun m : D ⟶ B ↦ (F.map m).hom) h) x

private abbrev J : Ideal A.carrier := Ideal.span {u}
private abbrev q := Ideal.Quotient.mkₐ ℚ J
private theorem kills_u : q u = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private def augC : (A.carrier ⧸ J) →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ J A.augmentation (fun _ h ↦
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by rfl : u ∈ RingHom.ker A.augmentation))) h)

private def C : AugmentedWeilAlgebra.{0} ℚ where
  carrier := CommAlgCat.of ℚ (A.carrier ⧸ J)
  augmentation := augC
  moduleFinite := Module.Finite.of_surjective q.toLinearMap (Ideal.Quotient.mkₐ_surjective ℚ J)
  order := 1
  augmentationKernel_pow_succ := by
    change RingHom.ker augC ^ 2 = ⊥
    have hk : RingHom.ker augC = (RingHom.ker A.augmentation).map (Ideal.Quotient.mk J) :=
      Ideal.ker_quotient_lift A.augmentation.toRingHom _
    have hs : RingHom.ker A.augmentation ^ 2 = ⊥ := A.augmentationKernel_pow_succ
    rw [hk, ← Ideal.map_pow, hs, Ideal.map_bot]

private def g : A ⟶ C := homMk q (Ideal.Quotient.liftₐ_comp _ _ _)

private def lastLinear : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj 1

private def keep : A.carrier →ₐ[ℚ] W.carrier :=
  (ULift.algEquiv.symm.toAlgHom.comp (TrivSqZeroExt.map lastLinear)).comp
    ULift.algEquiv.toAlgHom

private theorem v_survives : q v ≠ 0 := by
  intro hv
  have hu : keep u = 0 := by
    apply ULift.ext
    apply TrivSqZeroExt.ext
    · change (TrivSqZeroExt.map lastLinear u.down).fst = 0
      rw [TrivSqZeroExt.fst_map]
      rfl
    · change (TrivSqZeroExt.map lastLinear u.down).snd = 0
      rw [TrivSqZeroExt.snd_map]
      rfl
  have h : J ≤ RingHom.ker keep := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu)
  have hv' := h (Ideal.Quotient.eq_zero_iff_mem.mp hv)
  change keep v = 0 at hv'
  have read := congrArg (fun a : W.carrier ↦ a.down.snd 0) hv'
  change (TrivSqZeroExt.map lastLinear v.down).snd 0 = 0 at read
  rw [TrivSqZeroExt.snd_map] at read
  exact (one_ne_zero : (1 : ℚ) ≠ 0) read

private abbrev P := pushoutWeil f g
private abbrev outL : B.carrier →ₐ[ℚ] P.carrier := (F.map (pushoutWeilInl f g)).hom
private abbrev outR : C.carrier →ₐ[ℚ] P.carrier := (F.map (pushoutWeilInr f g)).hom

private abbrev tensorCarrier := (tensorProduct ℚ B C).carrier
private abbrev tenLeft : B.carrier →ₐ[ℚ] tensorCarrier :=
  (F.map (tensorProductIncludeLeft ℚ B C)).hom
private abbrev tenRight : C.carrier →ₐ[ℚ] tensorCarrier :=
  (F.map (tensorProductIncludeRight ℚ B C)).hom

private theorem identify (a : A.carrier) : outL (includeAlg a) = outR (q a) := by
  let quotient := Ideal.Quotient.mkₐ ℚ (pushoutRelations f g)
  change quotient (tenLeft (includeAlg a)) = quotient (tenRight (q a))
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨a, rfl⟩)

private theorem out_t2 : outL ((t : B.carrier) ^ 2) = 0 := by
  have left : (includeAlg u : B.carrier) = (t : B.carrier) ^ 2 := incl_u
  have right : (q u : C.carrier) = 0 := kills_u
  exact (congrArg outL left).symm.trans ((identify u).trans
    ((congrArg outR right).trans (map_zero outR)))

private theorem out_v : outR (q v) = 0 := by
  have left : (includeAlg v : B.carrier) = (t : B.carrier) ^ 2 * t := incl_v.trans (pow_succ t 2)
  calc
    _ = outL (includeAlg v) := (identify v).symm
    _ = outL ((t : B.carrier) ^ 2 * t) := congrArg outL left
    _ = outL ((t : B.carrier) ^ 2) * outL (t : B.carrier) := map_mul outL _ _
    _ = 0 := (congrArg (fun z : P.carrier ↦ z * outL t) out_t2).trans (zero_mul _)

example : q u = 0 ∧ q v ≠ 0 ∧ outL (t ^ 2) = 0 ∧ outR (q v) = 0 :=
  ⟨kills_u, v_survives, out_t2, out_v⟩

private def sendLinear (k : ℚ) : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi fun i ↦ if i = 0 then 0 else k • LinearMap.proj 0

private def sendAlg (k : ℚ) : W.carrier →ₐ[ℚ] A.carrier :=
  (ULift.algEquiv.symm.toAlgHom.comp (TrivSqZeroExt.map (sendLinear k))).comp
    ULift.algEquiv.toAlgHom

private def send (k : ℚ) : W ⟶ A := homMk (sendAlg k) (by
  apply AlgHom.ext
  intro x
  change (TrivSqZeroExt.map (sendLinear k) x.down).fst = x.down.fst
  exact TrivSqZeroExt.fst_map _ _)

private theorem send_formula (k : ℚ) (x : W.carrier) :
    sendAlg k x = algebraMap ℚ A.carrier x.down.fst + (k * x.down.snd 0) • v := by
  apply ULift.ext
  apply TrivSqZeroExt.ext
  · change (TrivSqZeroExt.map (sendLinear k) x.down).fst = x.down.fst + (k * x.down.snd 0) * 0
    rw [TrivSqZeroExt.fst_map, mul_zero, add_zero]
  · funext i
    change (TrivSqZeroExt.map (sendLinear k) x.down).snd i = 0 + (k * x.down.snd 0) * v.down.snd i
    rw [TrivSqZeroExt.snd_map]
    fin_cases i
    · change (0 : ℚ) = 0 + (k * x.down.snd 0) * 0
      rw [mul_zero, add_zero]
    · change k * x.down.snd 0 = 0 + (k * x.down.snd 0) * 1
      rw [mul_one, zero_add]

private abbrev quotientRight : A.carrier →ₐ[ℚ] P.carrier := outR.comp q

private theorem collapsed_read (k : ℚ) (x : W.carrier) :
    quotientRight (sendAlg k x) = quotientRight (algebraMap ℚ A.carrier x.down.fst) := by
  rw [send_formula, map_add, map_smul]
  have h : quotientRight v = 0 := out_v
  rw [h, smul_zero, add_zero]

private theorem collapse :
    (send 1 ≫ g) ≫ pushoutWeilInr f g = (send 0 ≫ g) ≫ pushoutWeilInr f g := by
  apply AugmentedWeilAlgebra.hom_ext
  apply AlgHom.ext
  intro x
  exact (collapsed_read 1 x).trans (collapsed_read 0 x).symm

private def probe : W.carrier := ULift.up (0, fun _ ↦ (1 : ℚ))

example : ¬ Mono (pushoutWeilInr f g) := by
  intro h
  have same := (cancel_mono (pushoutWeilInr f g)).mp collapse
  have read := DFunLike.congr_fun (congrArg (fun m : W ⟶ C ↦ (F.map m).hom) same) probe
  change q (sendAlg 1 probe) = q (sendAlg 0 probe) at read
  rw [send_formula, send_formula] at read
  change q (algebraMap ℚ A.carrier 0 + ((1 : ℚ) * 1) • v) =
    q (algebraMap ℚ A.carrier 0 + ((0 : ℚ) * 1) • v) at read
  exact v_survives (by simpa using read)

example : ¬ ∃ back : P ⟶ C, pushoutWeilInr f g ≫ back = 𝟙 C := by
  rintro ⟨back, inverse⟩
  have read := DFunLike.congr_fun (congrArg (fun m : C ⟶ C ↦ (F.map m).hom) inverse) (q v)
  let backAlg : P.carrier →ₐ[ℚ] C.carrier := (F.map back).hom
  change backAlg (outR (q v)) = q v at read
  exact v_survives (read.symm.trans ((congrArg backAlg out_v).trans (map_zero backAlg)))

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.PushoutMono
