/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.ResolvedNormalizedShuffle
import MathlibExt.Algebra.Category.ModuleCat.CycleClass
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# Nonflat polynomial coefficients and actual Connes SBI maps

The regular algebra is `ℤ[T]`, while the ground coefficient is `(ℤ/2)[T]`.
The actual regular Connes boundary on `1 ⊗ T` gives a nonzero degree-one
homology class detected by a derivation. The native SBI inclusion and boundary
and their resolved normalized counterparts give that same class.

Algebra substitution `T ↦ T²` and coefficient translation `T ↦ T+1` are both
nonidentity maps. Their actual tensor map sends this class to an explicit
boundary. Every comparison used for the resolved models is earned from the
free ground algebra; no flatness of the coefficient is assumed.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace ModuleCat.Algebra.Hochschild.RegularConnesNonflatTests

private abbrev F := ZMod 2
private abbrev A := Polynomial ℤ
private abbrev M := Polynomial F
private abbrev Mobj := ModuleCat.of ℤ M
private instance : Module.Projective ℤ A :=
  Module.Projective.of_basis (Polynomial.basisMonomials ℤ)

private abbrev L := GroundCyclic.regularMixed ℤ A
private abbrev Kmix := MixedComplex.DerivedGroundCoefficients.coefficientMixed ℤ L Mobj
private abbrev K := Kmix.underlying
private abbrev SBI := (((MixedComplex.coefficientSBIFunctor ℤ).obj Mobj).obj L)
private abbrev DSBI := MixedComplex.DerivedGroundCoefficients.diagram ℤ L Mobj

private def squareAlg : A →ₐ[ℤ] A := Polynomial.aeval ((Polynomial.X : A) ^ 2)
private def translateCoeff : M →ₐ[F] M := Polynomial.aeval ((Polynomial.X : M) + 1)
private def coeffMap : Mobj ⟶ Mobj :=
  ModuleCat.ofHom (translateCoeff.restrictScalars ℤ).toLinearMap
private def mixedMap : Kmix ⟶ Kmix :=
  MixedComplex.DerivedGroundCoefficients.coefficientMixedMap ℤ coeffMap
    (GroundCyclic.regularMap ℤ squareAlg)

private theorem two_M (m : M) : (2 : ℤ) • m = 0 := by
  have h : (2 : M) = 0 := by change Polynomial.C (2 : F) = 0; norm_num
  norm_num [zsmul_eq_mul, h]

example : ¬ Module.Flat ℤ M := by
  intro h
  letI : Module.Flat ℤ M := h
  have hr : IsRegular (2 : ℤ) := by constructor <;> intro x y h <;> omega
  have hi : Function.Injective (fun m : M => (2 : ℤ) • m) :=
    Module.Flat.isSMulRegular_of_isRegular hr
  exact one_ne_zero (hi (by rw [two_M, smul_zero]))

example : squareAlg ≠ AlgHom.id ℤ A := by
  intro h
  have hx := congrArg (fun g : A →ₐ[ℤ] A => (g Polynomial.X).coeff 1) h
  norm_num [squareAlg] at hx

example : coeffMap ≠ 𝟙 Mobj := by
  intro h
  have hx := congrArg (fun f : Mobj ⟶ Mobj => (f.hom Polynomial.X).coeff 0) h
  norm_num [coeffMap, translateCoeff] at hx

private def word0 (a : A) : L.underlying.X 0 :=
  a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)
private def word1 (a b : A) : L.underlying.X 1 :=
  a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => b)
private def word2 (a b c : A) : L.underlying.X 2 :=
  a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (Fin.cons b (fun _ : Fin 1 => c))
private def x0 : K.X 0 := (1 : M) ⊗ₜ[ℤ] word0 Polynomial.X
private def x0Sq : K.X 0 := (1 : M) ⊗ₜ[ℤ] word0 (Polynomial.X ^ 2)
private def bx : K.X 1 := (Kmix.B 0).hom x0
private def bxSq : K.X 1 := (Kmix.B 0).hom x0Sq

private theorem regular_d_eq (i j : ℕ) :
    L.underlying.d i j = (Symmetric.chainComplex ℤ A A).d i j := by
  have h := (GroundCyclic.regularHochschildIso ℤ A).hom.comm i j
  simpa only [GroundCyclic.regularHochschildIso_hom_f,
    Category.id_comp, Category.comp_id] using h.symm

private theorem d10_zero : K.d 1 0 = 0 := by
  change ((ModuleCat.tensorBifunctorAt ℤ).obj Mobj).map (L.underlying.d 1 0) = 0
  rw [regular_d_eq, Symmetric.boundary_one_zero, Functor.map_zero]

private theorem cycle1 (x : K.X 1) : (K.sc 1).g.hom x = 0 := by
  change (K.d 1 ((ComplexShape.down ℕ).next 1)).hom x = 0
  rw [ComplexShape.next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
    d10_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

private theorem cycle0 (x : K.X 0) : (K.sc 0).g.hom x = 0 := by
  change (K.d 0 ((ComplexShape.down ℕ).next 0)).hom x = 0
  rw [K.shape _ _ (by simp [ComplexShape.down_Rel]), ModuleCat.hom_zero,
    LinearMap.zero_apply]

private def class0 : K.homology 0 := ShortComplex.moduleCycleClass (K.sc 0) x0 (cycle0 x0)
private def classB : K.homology 1 := ShortComplex.moduleCycleClass (K.sc 1) bx (cycle1 bx)
private def classBSq : K.homology 1 :=
  ShortComplex.moduleCycleClass (K.sc 1) bxSq (cycle1 bxSq)

private def δ : Derivation ℤ A A where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by
    change Polynomial.derivative (p * q) = p * Polynomial.derivative q +
      q * Polynomial.derivative p
    rw [Polynomial.derivative_mul, mul_comm (Polynomial.derivative p) q, add_comm]

private def scalar0 : A →ₗ[ℤ] F :=
  ((Int.castRingHom F).toAddMonoidHom.toIntLinearMap).comp (Polynomial.lcoeff ℤ 0)
private def coefficient0 : M →ₗ[ℤ] F := (Polynomial.lcoeff F 0).restrictScalars ℤ
private def wordReader : L.underlying.X 1 →ₗ[ℤ] F :=
  scalar0.comp (Symmetric.degreeOneDerivation ℤ A A δ)
private def reader : K.X 1 →ₗ[ℤ] F :=
  (LinearMap.mul' ℤ F).comp (TensorProduct.map coefficient0 wordReader)

private theorem wordReader_tprod (a b : A) :
    wordReader (word1 a b) = ((Polynomial.derivative b * a).coeff 0 : F) := by
  rw [wordReader, LinearMap.comp_apply, word1, Symmetric.degreeOneDerivation_tprod]
  rfl

private theorem reader_tmul (m : M) (x : L.underlying.X 1) :
    reader (m ⊗ₜ[ℤ] x) = m.coeff 0 * wordReader x := by
  rw [reader, LinearMap.comp_apply, TensorProduct.map_tmul]
  rfl

private theorem bx_eq : bx = (1 : M) ⊗ₜ[ℤ]
    (word1 1 Polynomial.X + word1 Polynomial.X 1) := by
  rw [bx, x0, MixedComplex.coefficientFunctor_B_tmul, GroundCyclic.regularMixed_B,
    word0, NonUnital.connesBoundary_zero_tprod]
  rfl

private theorem bxSq_eq : bxSq = (1 : M) ⊗ₜ[ℤ]
    (word1 1 (Polynomial.X ^ 2) + word1 (Polynomial.X ^ 2) 1) := by
  rw [bxSq, x0Sq, MixedComplex.coefficientFunctor_B_tmul, GroundCyclic.regularMixed_B,
    word0, NonUnital.connesBoundary_zero_tprod]
  rfl

private theorem reader_bx : reader bx = 1 := by
  rw [bx_eq, reader_tmul, map_add, wordReader_tprod, wordReader_tprod]
  norm_num

example : reader bx = 1 := reader_bx

private theorem reader_boundary (y : K.X 2) : reader ((K.d 2 1).hom y) = 0 := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m y =>
      rw [MixedComplex.coefficientFunctor_d_tmul, reader_tmul]
      have hy : wordReader ((L.underlying.d 2 1).hom y) = 0 := by
        rw [regular_d_eq]
        change scalar0 (Symmetric.degreeOneDerivation ℤ A A δ
          (Symmetric.algebraBoundary ℤ A A 1 y)) = 0
        rw [Symmetric.degreeOneDerivation_boundary_apply, map_zero]
      rw [hy, mul_zero]
  | add y z hy hz => simp only [map_add, hy, hz, add_zero]

private theorem classB_ne_zero : classB ≠ 0 := by
  intro h
  have hb := (ShortComplex.moduleCycleClass_eq_zero_iff (K.sc 1) bx (cycle1 bx)).mp h
  change bx ∈ LinearMap.range (K.d ((ComplexShape.down ℕ).prev 1) 1).hom at hb
  rw [ComplexShape.prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at hb
  obtain ⟨y, hy⟩ := hb
  have e := reader_boundary y
  rw [hy, reader_bx] at e
  exact one_ne_zero e

example : classB ≠ 0 := classB_ne_zero

private def z0 : K.cycles 0 := (K.sc 0).moduleCatCyclesIso.inv.hom ⟨x0, cycle0 x0⟩
private def zB : K.cycles 1 := (K.sc 1).moduleCatCyclesIso.inv.hom ⟨bx, cycle1 bx⟩

private theorem cyclesB_z0 : (Kmix.cyclesB 0).hom z0 = zB := by
  apply (ModuleCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
  have h := ConcreteCategory.congr_hom (Kmix.cyclesB_iCycles 0) z0
  have h0 := ConcreteCategory.congr_hom (K.sc 0).moduleCatCyclesIso_inv_iCycles
    ⟨x0, cycle0 x0⟩
  have h1 := ConcreteCategory.congr_hom (K.sc 1).moduleCatCyclesIso_inv_iCycles
    ⟨bx, cycle1 bx⟩
  change (K.iCycles 1).hom ((Kmix.cyclesB 0).hom z0) =
    (Kmix.B 0).hom ((K.iCycles 0).hom z0) at h
  rw [h0] at h
  exact h.trans h1.symm

private theorem native_I_B_value : (SBI.B 0).hom ((SBI.I 0).hom class0) = classB := by
  have h := ConcreteCategory.congr_hom
    (MixedComplex.coefficientSBIFunctor_I_B_on_cycles ℤ Mobj L 0) z0
  rw [class0, classB, ShortComplex.moduleCycleClass_eq_homologyπ,
    ShortComplex.moduleCycleClass_eq_homologyπ]
  change (SBI.B 0).hom ((SBI.I 0).hom ((K.homologyπ 0).hom z0)) =
    (K.homologyπ 1).hom zB
  exact h.trans (congrArg (K.homologyπ 1).hom cyclesB_z0)

example : (SBI.B 0).hom ((SBI.I 0).hom class0) = classB := native_I_B_value

example : SBI.B 0 ≠ 0 := by
  intro h
  have e := native_I_B_value
  rw [h, ModuleCat.hom_zero, LinearMap.zero_apply] at e
  exact classB_ne_zero e.symm

private abbrev hIso (n : ℕ) :=
  MixedComplex.DerivedGroundCoefficients.ordinaryHomologyIso ℤ L Mobj n
private abbrev hcIso (n : ℕ) :=
  MixedComplex.DerivedGroundCoefficients.cyclicHomologyIso ℤ L Mobj n
private def derived0 : DSBI.H 0 := (hIso 0).inv.hom class0
private def derivedB : DSBI.H 1 := (hIso 1).inv.hom classB

private theorem derived_I_B_value :
    (DSBI.B 0).hom ((DSBI.I 0).hom derived0) = derivedB := by
  have h0 := ConcreteCategory.congr_hom (hIso 0).inv_hom_id class0
  have hc := ConcreteCategory.congr_hom (hcIso 0).inv_hom_id ((SBI.I 0).hom class0)
  change (hIso 1).inv.hom ((SBI.B 0).hom ((hcIso 0).hom.hom
    ((hcIso 0).inv.hom ((SBI.I 0).hom ((hIso 0).hom.hom
      ((hIso 0).inv.hom class0)))))) = (hIso 1).inv.hom classB
  rw [h0, hc, native_I_B_value]

example : (DSBI.B 0).hom ((DSBI.I 0).hom derived0) = derivedB := derived_I_B_value

private theorem derivedB_ne_zero : derivedB ≠ 0 := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (hIso 1).inv).mp inferInstance
  exact classB_ne_zero (hi (h.trans (hIso 1).inv.hom.map_zero.symm))

example : derivedB ≠ 0 := derivedB_ne_zero

private def normalizedBClass : (GroundCyclic.normalizedModel ℤ (A := A) Mobj).homology 1 :=
  (GroundCyclic.normalizedHomologyIso ℤ (A := A) Mobj 1).hom.hom derivedB

example : normalizedBClass ≠ 0 := by
  intro h
  have hi := (ModuleCat.mono_iff_injective
    (GroundCyclic.normalizedHomologyIso ℤ (A := A) Mobj 1).hom).mp inferInstance
  exact derivedB_ne_zero (hi (h.trans
    (GroundCyclic.normalizedHomologyIso ℤ (A := A) Mobj 1).hom.hom.map_zero.symm))

example : (GroundCyclic.normalizedB ℤ A Mobj 0).hom
    ((DSBI.I 0).hom derived0) = normalizedBClass := by
  change (GroundCyclic.normalizedHomologyIso ℤ (A := A) Mobj 1).hom.hom
    ((DSBI.B 0).hom ((DSBI.I 0).hom derived0)) = _
  rw [derived_I_B_value]
  rfl

private def tt : K.X 2 := (1 : M) ⊗ₜ[ℤ] word2 1 Polynomial.X Polynomial.X
private def degenerateSq : K.X 2 :=
  (1 : M) ⊗ₜ[ℤ] word2 (Polynomial.X ^ 2) 1 1
private def squareBoundaryWitness : K.X 2 := -tt + degenerateSq

private theorem boundary_tt : (K.d 2 1).hom tt =
    -((1 : M) ⊗ₜ[ℤ] word1 1 (Polynomial.X ^ 2)) := by
  rw [tt, MixedComplex.coefficientFunctor_d_tmul, regular_d_eq]
  simp only [word2, chainComplex_d, boundary_two_tprod, TensorProduct.tmul_add,
    TensorProduct.tmul_sub]
  have h2 : (1 : M) + 1 = 0 := by change Polynomial.C ((1 : F) + 1) = 0; norm_num
  have hzero : (1 : M) ⊗ₜ[ℤ] word1 Polynomial.X Polynomial.X +
      (1 : M) ⊗ₜ[ℤ] word1 Polynomial.X Polynomial.X = 0 := by
    rw [← TensorProduct.add_tmul, h2, TensorProduct.zero_tmul]
  rw [pow_two]
  change (1 : M) ⊗ₜ[ℤ] word1 Polynomial.X Polynomial.X -
      (1 : M) ⊗ₜ[ℤ] word1 1 (Polynomial.X * Polynomial.X) +
      (1 : M) ⊗ₜ[ℤ] word1 Polynomial.X Polynomial.X =
        -((1 : M) ⊗ₜ[ℤ] word1 1 (Polynomial.X * Polynomial.X))
  calc
    _ = ((1 : M) ⊗ₜ[ℤ] word1 Polynomial.X Polynomial.X +
      (1 : M) ⊗ₜ[ℤ] word1 Polynomial.X Polynomial.X) -
        (1 : M) ⊗ₜ[ℤ] word1 1 (Polynomial.X * Polynomial.X) := by abel
    _ = _ := by rw [hzero, zero_sub]

private theorem boundary_degenerateSq :
    (K.d 2 1).hom degenerateSq = (1 : M) ⊗ₜ[ℤ] word1 (Polynomial.X ^ 2) 1 := by
  rw [degenerateSq, MixedComplex.coefficientFunctor_d_tmul, regular_d_eq]
  simp only [word2, chainComplex_d, boundary_two_tprod, one_mul, mul_one,
    TensorProduct.tmul_add, TensorProduct.tmul_sub, sub_self, zero_add]
  rfl

private theorem squareBoundary : (K.d 2 1).hom squareBoundaryWitness = bxSq := by
  rw [squareBoundaryWitness, map_add, map_neg, boundary_tt, neg_neg,
    boundary_degenerateSq, bxSq_eq, TensorProduct.tmul_add]

example : classBSq = 0 := by
  apply (ShortComplex.moduleCycleClass_eq_zero_iff (K.sc 1) bxSq (cycle1 bxSq)).mpr
  change bxSq ∈ LinearMap.range (K.d ((ComplexShape.down ℕ).prev 1) 1).hom
  rw [ComplexShape.prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)]
  exact ⟨squareBoundaryWitness, squareBoundary⟩

private theorem mixedMap_x0 : (mixedMap.underlying.f 0).hom x0 = x0Sq := by
  rw [mixedMap, MixedComplex.DerivedGroundCoefficients.coefficientMixedMap,
    MixedComplex.comp_underlying, HomologicalComplex.comp_f]
  rw [x0, MixedComplex.coefficientFunctor_map_f_tmul,
    MixedComplex.coefficientFunctor_obj_map_f_tmul]
  rw [word0, GroundCyclic.regularMap_f_tprod]
  simp only [coeffMap, translateCoeff, Polynomial.aeval_one, map_one,
    squareAlg, Polynomial.aeval_X]
  rfl

private theorem mixedMap_bx : (mixedMap.underlying.f 1).hom bx = bxSq := by
  have h := ConcreteCategory.congr_hom (mixedMap.comm_B' 0) x0
  change (Kmix.B 0).hom ((mixedMap.underlying.f 0).hom x0) =
    (mixedMap.underlying.f 1).hom bx at h
  rw [mixedMap_x0] at h
  exact h.symm

example : (mixedMap.underlying.f 1).hom bx = bxSq := mixedMap_bx

private theorem mixedMap_classB_zero :
    (HomologicalComplex.homologyMap mixedMap.underlying 1).hom classB = 0 := by
  have h := ShortComplex.moduleCycleClass_naturality (K.sc 1)
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (.down ℕ) 1).map
      mixedMap.underlying) bx (cycle1 bx) (cycle1 ((mixedMap.underlying.f 1).hom bx))
  rw [mixedMap_bx] at h
  have hz : classBSq = 0 := by
    apply (ShortComplex.moduleCycleClass_eq_zero_iff (K.sc 1) bxSq (cycle1 bxSq)).mpr
    change bxSq ∈ LinearMap.range (K.d ((ComplexShape.down ℕ).prev 1) 1).hom
    rw [ComplexShape.prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)]
    exact ⟨squareBoundaryWitness, squareBoundary⟩
  exact h.trans hz

example : (HomologicalComplex.homologyMap mixedMap.underlying 1).hom classB = 0 :=
  mixedMap_classB_zero

private abbrev dMap := MixedComplex.DerivedGroundCoefficients.map ℤ coeffMap
  (GroundCyclic.regularMap ℤ squareAlg)

example : (dMap.hMap 1).hom derivedB = 0 := by
  have he := ConcreteCategory.congr_hom (hIso 1).inv_hom_id classB
  change (hIso 1).inv.hom ((HomologicalComplex.homologyMap mixedMap.underlying 1).hom
    ((hIso 1).hom.hom ((hIso 1).inv.hom classB))) = 0
  rw [he, mixedMap_classB_zero, map_zero]

example : DSBI.S 0 ≫ dMap.hcMap 0 = dMap.hcMap 2 ≫ DSBI.S 0 :=
  dMap.S_naturality 0

example : (dMap.hcMap 0) ≫ GroundCyclic.normalizedB ℤ A Mobj 0 =
    GroundCyclic.normalizedB ℤ A Mobj 0 ≫
      GroundCyclic.normalizedBaseChange ℤ squareAlg coeffMap 1 :=
  GroundCyclic.normalizedB_naturality ℤ squareAlg coeffMap 0

example : GroundCyclic.normalizedBaseChange ℤ squareAlg coeffMap 0 ≫
    GroundCyclic.normalizedI ℤ A Mobj 0 = GroundCyclic.normalizedI ℤ A Mobj 0 ≫
      dMap.hcMap 0 :=
  GroundCyclic.normalizedI_naturality ℤ squareAlg coeffMap 0

end ModuleCat.Algebra.Hochschild.RegularConnesNonflatTests
