/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua, Codex -/
module

import MathlibExt.Algebra.Homology.CochainHomologyZero
import MathlibExt.Algebra.Homology.CochainComplex.FiniteCotruncation
import MathlibExt.Algebra.Homology.HomologicalComplex.EndpointCofreeBasic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Data.Matrix.Basis

/-!
# Nonzero cofree cohomology and the cotruncation boundary

The canonical cofree complex over the left regular `M₂(ℤ)`-module has differential
`(a,b) ↦ (b,0)`. Native biproduct kernels and composition with a monomorphism identify
its degree-zero cohomology with its first coefficient. The induced map from right
multiplication by `E₀₁` sends the nonzero cohomology coefficient `E₁₀` to `E₁₁`.

The second coefficient `E₀₁` has nonzero differential. Cotruncation at zero retains that
coefficient and kills its outgoing differential, while cotruncation at one preserves the
actual degree-zero cohomology map. This checks the strict below-cutoff condition without
assuming a homology outcome or a chosen injectivity certificate.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.CofreeKernelCotruncation

private abbrev R := Matrix (Fin 2) (Fin 2) ℤ
private abbrev C := ModuleCat.{0} R
private abbrev V : C := ModuleCat.of R R
private abbrev I (_ : ℕ) : C := V
private abbrev shape := ComplexShape.up ℕ
private abbrev K : CochainComplex C ℕ := endpointCofree shape I
private abbrev N0 := endpointCofreeNextTerm shape I 0
private abbrev i0 : V ⟶ K.X 0 := endpointCofreeInclusion shape I 0
private abbrev i1 : V ⟶ K.X 1 := endpointCofreeInclusion shape I 1
private abbrev p0 : K.X 0 ⟶ V := endpointCofreeProjection shape I 0
private abbrev p1 : K.X 1 ⟶ V := endpointCofreeProjection shape I 1
private abbrev s0 : K.X 0 ⟶ N0 := endpointCofreeSecondProjection shape I 0
private abbrev nextIso : N0 ≅ V :=
  endpointCofreeNextTermIso I (c := shape) (i := 0) (j := 1) (by rfl)

private def e01 : R := Matrix.single 0 1 1
private def e10 : R := Matrix.single 1 0 1
private def e11 : R := Matrix.single 1 1 1

private lemma e01_ne_zero : e01 ≠ 0 := by
  intro h
  have hh := congrArg (fun m : R => m 0 1) h
  simpa [e01] using hh

private lemma e10_ne_zero : e10 ≠ 0 := by
  intro h
  have hh := congrArg (fun m : R => m 1 0) h
  simpa [e10] using hh

private lemma d_formula : K.d 0 1 = s0 ≫ nextIso.hom ≫ i1 :=
  endpointCofree_d I (c := shape) (i := 0) (j := 1) (by rfl)

private instance : Mono i1 :=
  mono_of_mono_fac (endpointCofreeInclusion_projection shape I 1)

private lemma i0_d : i0 ≫ K.d 0 1 = 0 := by
  rw [d_formula, ← Category.assoc,
    endpointCofreeInclusion_secondProjection, zero_comp]

private def coefficientFork : KernelFork (K.d 0 1) := KernelFork.ofι i0 i0_d

private def coefficientForkIsLimit : IsLimit coefficientFork :=
  isKernelCompMono (biprod.isKernelSndKernelFork V N0) (nextIso.hom ≫ i1) d_formula

private def kernelIso : kernel (K.d 0 1) ≅ V :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel (K.d 0 1)) coefficientForkIsLimit

private def h0Iso : K.homology 0 ≅ V :=
  CochainComplex.cohomologyZeroIsoKernel K ≪≫ kernelIso

private lemma kernelIso_inclusion : kernelIso.hom ≫ i0 = kernel.ι (K.d 0 1) :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (kernelIsKernel (K.d 0 1)) coefficientForkIsLimit WalkingParallelPair.zero

private lemma h0Iso_inclusion : h0Iso.hom ≫ i0 = CochainComplex.cohomologyZeroι K := by
  change (CochainComplex.cohomologyZeroIsoKernel K).hom ≫ kernelIso.hom ≫ i0 = _
  rw [kernelIso_inclusion]
  exact CochainComplex.cohomologyZeroIsoKernel_ι K

private lemma h0Iso_projection : h0Iso.hom = CochainComplex.cohomologyZeroι K ≫ p0 := by
  calc
    h0Iso.hom = h0Iso.hom ≫ (i0 ≫ p0) := by
      rw [endpointCofreeInclusion_projection, Category.comp_id]
    _ = (h0Iso.hom ≫ i0) ≫ p0 := (Category.assoc _ _ _).symm
    _ = CochainComplex.cohomologyZeroι K ≫ p0 := by rw [h0Iso_inclusion]

private def rightMul : V ⟶ V := ModuleCat.ofHom {
  toFun := fun x => x * e01
  map_add' := fun x y => add_mul x y e01
  map_smul' := fun r x => by simp only [smul_eq_mul, mul_assoc, RingHom.id_apply]
}

private abbrev f : K ⟶ K := endpointCofreeMap shape (fun _ => rightMul)

private lemma h0_map : homologyMap f 0 ≫ h0Iso.hom = h0Iso.hom ≫ rightMul := by
  have hf : f.f 0 ≫ p0 = p0 ≫ rightMul :=
    endpointCofreeMap_fst shape (fun _ => rightMul) 0
  calc
    homologyMap f 0 ≫ h0Iso.hom =
        homologyMap f 0 ≫ (CochainComplex.cohomologyZeroι K ≫ p0) :=
      congrArg (fun m => homologyMap f 0 ≫ m) h0Iso_projection
    _ = (homologyMap f 0 ≫ CochainComplex.cohomologyZeroι K) ≫ p0 :=
      (Category.assoc _ _ _).symm
    _ = (CochainComplex.cohomologyZeroι K ≫ f.f 0) ≫ p0 :=
      congrArg (fun m => m ≫ p0) (CochainComplex.cohomologyZeroι_naturality f)
    _ = CochainComplex.cohomologyZeroι K ≫ (f.f 0 ≫ p0) := Category.assoc _ _ _
    _ = CochainComplex.cohomologyZeroι K ≫ (p0 ≫ rightMul) :=
      congrArg (fun m => CochainComplex.cohomologyZeroι K ≫ m) hf
    _ = (CochainComplex.cohomologyZeroι K ≫ p0) ≫ rightMul :=
      (Category.assoc _ _ _).symm
    _ = h0Iso.hom ≫ rightMul := congrArg (fun m => m ≫ rightMul) h0Iso_projection.symm

example : h0Iso.inv.hom e10 ≠ 0 := by
  intro h
  have hh := ConcreteCategory.congr_hom h0Iso.inv_hom_id e10
  change h0Iso.hom.hom (h0Iso.inv.hom e10) = e10 at hh
  rw [h, map_zero] at hh
  exact e10_ne_zero hh.symm

example : h0Iso.hom.hom ((homologyMap f 0).hom (h0Iso.inv.hom e10)) = e11 := by
  have h := ConcreteCategory.congr_hom h0_map (h0Iso.inv.hom e10)
  change h0Iso.hom.hom ((homologyMap f 0).hom (h0Iso.inv.hom e10)) =
    rightMul.hom (h0Iso.hom.hom (h0Iso.inv.hom e10)) at h
  have hx := ConcreteCategory.congr_hom h0Iso.inv_hom_id e10
  change h0Iso.hom.hom (h0Iso.inv.hom e10) = e10 at hx
  rw [hx] at h
  exact h.trans (by change e10 * e01 = e11; simp [e10, e01, e11])

private def secondPoint (r : R) : K.X 0 :=
  (biprod.inr : N0 ⟶ K.X 0).hom (nextIso.inv.hom r)

private lemma second_decode (r : R) : nextIso.hom.hom (s0.hom (secondPoint r)) = r := by
  have h : (biprod.inr : N0 ⟶ K.X 0) ≫ s0 = 𝟙 N0 := biprod.inr_snd
  have hx := ConcreteCategory.congr_hom h (nextIso.inv.hom r)
  change s0.hom (secondPoint r) = nextIso.inv.hom r at hx
  exact (congrArg nextIso.hom.hom hx).trans
    (ConcreteCategory.congr_hom nextIso.inv_hom_id r)

private lemma second_d_value (r : R) : p1.hom ((K.d 0 1).hom (secondPoint r)) = r := by
  have h : K.d 0 1 ≫ p1 = s0 ≫ nextIso.hom := by
    simp only [d_formula, Category.assoc,
      endpointCofreeInclusion_projection, Category.comp_id]
  have hx := ConcreteCategory.congr_hom h (secondPoint r)
  change p1.hom ((K.d 0 1).hom (secondPoint r)) =
    nextIso.hom.hom (s0.hom (secondPoint r)) at hx
  exact hx.trans (second_decode r)

example : (K.d 0 1).hom (secondPoint e01) ≠ 0 := by
  intro h
  have hh := second_d_value e01
  rw [h, map_zero] at hh
  exact e01_ne_zero hh.symm

example : (K.finiteCotruncation 0).d 0 1 = 0 :=
  (CochainComplex.finiteCotruncation_isZero K 0 1 (by decide)).eq_of_tgt _ _

private abbrev topIso := K.finiteCotruncationXIso 0 0 (by decide)

example : nextIso.hom.hom (s0.hom (topIso.hom.hom
    (((K.πFiniteCotruncation 0).f 0).hom (secondPoint e01)))) = e01 := by
  have h : (K.πFiniteCotruncation 0).f 0 ≫ topIso.hom = 𝟙 (K.X 0) := by
    rw [CochainComplex.πFiniteCotruncation_f K 0 0 (by decide), Iso.inv_hom_id]
  have hx := ConcreteCategory.congr_hom h (secondPoint e01)
  change topIso.hom.hom (((K.πFiniteCotruncation 0).f 0).hom (secondPoint e01)) =
    secondPoint e01 at hx
  exact (congrArg (fun x => nextIso.hom.hom (s0.hom x)) hx).trans (second_decode e01)

private abbrev belowIso := K.finiteCotruncationHomologyIso 1 0 (by decide)

example : h0Iso.hom.hom (belowIso.inv.hom
    ((homologyMap (K.πFiniteCotruncation 1) 0).hom (h0Iso.inv.hom e10))) = e10 := by
  have h : homologyMap (K.πFiniteCotruncation 1) 0 ≫ belowIso.inv =
      𝟙 (K.homology 0) := by
    rw [← CochainComplex.finiteCotruncationHomologyIso_hom K 1 0 (by decide), Iso.hom_inv_id]
  have hx := ConcreteCategory.congr_hom h (h0Iso.inv.hom e10)
  exact (congrArg h0Iso.hom.hom hx).trans
    (ConcreteCategory.congr_hom h0Iso.inv_hom_id e10)

end MathlibExtTest.CofreeKernelCotruncation
