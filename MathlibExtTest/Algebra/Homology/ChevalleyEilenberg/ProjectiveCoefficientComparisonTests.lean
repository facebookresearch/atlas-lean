/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public
import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveTensorComparison
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Nonfree projective Lie modules and nonzero torsion Tor classes

The first-factor action of R=Z×Z on Z is a split summand of the regular
R-module, hence projective. The second idempotent annihilates it, so it is
not free. Its abelian Lie algebra has zero bracket.

Right enveloping coefficients are two copies of ZMod 2, acting through
the actual augmentation and first-factor residue map. The coefficient
boundary is zero in the two degrees relevant to H1. The class of the
degree-one generator with coefficient (1,0) maps to a nonzero Tor1 class.
A tensor detector reads that coefficient from the actual comparison.
The coefficient swap sends it to the distinct class detected by (0,1).
-/

@[expose] public section
noncomputable section
open CategoryTheory ChevalleyEilenberg MulOpposite
open scoped TensorProduct ModuleCat.Algebra

namespace MathlibExtTest.ProjectiveCoefficientComparison

private abbrev R := ℤ × ℤ
private abbrev V := ZMod 2 × ZMod 2
private instance : Algebra R ℤ := (RingHom.fst ℤ ℤ).toAlgebra
private instance : LieRing ℤ := LieRing.ofAssociativeRing
private instance : LieAlgebra R ℤ := LieAlgebra.ofAssociativeAlgebra
private instance : Fact (1 < 2) := ⟨by decide⟩

private def inclusion : ℤ →ₗ[R] R where
  toFun z := (z, 0)
  map_add' _ _ := rfl
  map_smul' r z := by
    change (r.1 * z, 0) = (r.1 * z, r.2 * 0)
    simp only [mul_zero]

private def projection : R →ₗ[R] ℤ where
  toFun r := r.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma split : projection.comp inclusion = LinearMap.id := by
  ext z
  rfl

private instance : Module.Projective R ℤ :=
  Module.Projective.of_split inclusion projection split

private lemma notFree : ¬ Module.Free R ℤ := by
  intro h
  let : Module.Free R ℤ := h
  have h0 : ((0, 1) : R) = 0 :=
    eq_of_smul_eq_smul (α := ℤ) (fun z => by
      change (0 : ℤ) * z = 0 * z
      rfl)
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg Prod.snd h0)

private abbrev U := UniversalEnvelopingAlgebra R ℤ
private def residue : R →+* ZMod 2 :=
  (Int.castRingHom (ZMod 2)).comp (RingHom.fst ℤ ℤ)
private def coefficientMap : Uᵐᵒᵖ →+* ZMod 2 :=
  (residue.comp (UniversalEnvelopingAlgebra.augmentation R ℤ).toRingHom).fromOpposite
    (fun x y => Commute.all _ _)
private instance coefficientModule : Module Uᵐᵒᵖ V :=
  Module.compHom V coefficientMap
private def N : ModuleCat.{0} Uᵐᵒᵖ :=
  ModuleCat.of Uᵐᵒᵖ V
private abbrev M := rightCoefficients R ℤ N
private abbrev C := rightEnvelopingCoefficientComplex R ℤ N
private abbrev T := rightEnvelopingTor R ℤ N 1

private lemma coefficientMap_ι (x : ℤ) :
    coefficientMap (op (UniversalEnvelopingAlgebra.ι R x)) = 0 := by
  change residue (UniversalEnvelopingAlgebra.augmentation R ℤ
    (UniversalEnvelopingAlgebra.ι R x)) = 0
  rw [UniversalEnvelopingAlgebra.augmentation_ι, map_zero]

private lemma coefficientMap_algebraMap (r : R) :
    coefficientMap (algebraMap R Uᵐᵒᵖ r) = residue r := by
  change residue (UniversalEnvelopingAlgebra.augmentation R ℤ
    (algebraMap R U r)) = residue r
  rw [(UniversalEnvelopingAlgebra.augmentation R ℤ).commutes]
  simp

private instance : LieModule.IsTrivial ℤ M where
  trivial x m := by
    rw [rightCoefficients_lie]
    change -(coefficientMap (op (UniversalEnvelopingAlgebra.ι R x)) •
      (show V from m)) = 0
    rw [coefficientMap_ι, zero_smul, neg_zero]

private lemma bracket_zero (x y : ℤ) : ⁅x, y⁆ = 0 := by
  change x * y - y * x = 0
  rw [mul_comm x y, sub_self]

private lemma bracket_d_zero : differential R ℤ 0 = 0 := by
  apply exteriorPower.linearMap_ext (R := R) (n := 1) (M := ℤ) (N := ⋀[R]^0 ℤ)
  apply AlternatingMap.ext
  intro v
  apply Subtype.ext
  change (differential R ℤ 0 (exteriorPower.ιMulti R 1 v) : ExteriorAlgebra R ℤ) = 0
  rw [differential_coe, exteriorPower.ιMulti_apply_coe]
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    mul_one]
  exact boundary_ι R ℤ (v 0)

private lemma bracket_d_one : differential R ℤ 1 = 0 := by
  apply exteriorPower.linearMap_ext (R := R) (n := 2) (M := ℤ) (N := ⋀[R]^1 ℤ)
  apply AlternatingMap.ext
  intro v
  apply Subtype.ext
  change (differential R ℤ 1 (exteriorPower.ιMulti R 2 v) : ExteriorAlgebra R ℤ) = 0
  rw [differential_coe, exteriorPower.ιMulti_apply_coe]
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    Function.comp_apply, mul_one]
  rw [boundary_ι_mul_ι, bracket_zero, map_zero, neg_zero]

private lemma d10 : C.d 1 0 = 0 := by
  rw [coefficientComplex_d_succ, coefficientDifferential_eq_bracket_of_isTrivial,
    bracket_d_zero, LinearMap.rTensor_zero]
  rfl

private lemma d21 : C.d 2 1 = 0 := by
  rw [coefficientComplex_d_succ, coefficientDifferential_eq_bracket_of_isTrivial,
    bracket_d_one, LinearMap.rTensor_zero]
  rfl

private def cycleIso : C.cycles 1 ≅ C.X 1 :=
  C.iCyclesIso 1 0
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)) d10
private def classIso : C.X 1 ≅ C.homology 1 :=
  cycleIso.symm ≪≫ C.isoHomologyπ 2 1
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)) d21

private def word : ⋀[R]^1 ℤ := exteriorPower.ιMulti R 1 (fun _ => (1 : ℤ))
private def z (m : M) : C.X 1 := word ⊗ₜ[R] m
private def classOf (m : M) : C.homology 1 := classIso.hom (z m)
private def comparison : C.homology 1 ≅ T :=
  rightCoefficientHomologyIsoTor_ofProjective R ℤ N 1
private def torClass (m : M) : T := comparison.hom (classOf m)

private def detector : C.X 1 →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap.comp
    ((inclusion.comp (exteriorPower.oneEquiv R ℤ).toLinearMap).rTensor M)

private lemma detector_z (m : M) : detector (z m) = m := by
  change TensorProduct.lid R M
    (((inclusion.comp (exteriorPower.oneEquiv R ℤ).toLinearMap).rTensor M)
      (word ⊗ₜ[R] m)) = m
  rw [LinearMap.rTensor_tmul, LinearMap.comp_apply]
  change TensorProduct.lid R M
    (inclusion (exteriorPower.oneEquiv R ℤ
      (exteriorPower.ιMulti R 1 (fun _ => (1 : ℤ)))) ⊗ₜ[R] m) = m
  rw [exteriorPower.oneEquiv_ιMulti, TensorProduct.lid_tmul]
  change ((1, 0) : R) • m = m
  rw [rightCoefficients_smul]
  change coefficientMap (algebraMap R Uᵐᵒᵖ ((1, 0) : R)) • (show V from m) = m
  rw [coefficientMap_algebraMap]
  change (1 : ZMod 2) • (show V from m) = m
  exact one_smul (ZMod 2) (show V from m)

private def torDetector (t : T) : M :=
  detector (classIso.inv (comparison.inv t))

private lemma torDetector_class (m : M) : torDetector (torClass m) = m := by
  change detector
    (classIso.inv (comparison.inv (comparison.hom (classIso.hom (z m))))) = m
  rw [ModuleCat.inv_hom_apply, ModuleCat.inv_hom_apply, detector_z]

private lemma torDetector_zero : torDetector (0 : T) = 0 := by
  unfold torDetector
  rw [comparison.inv.hom.map_zero, classIso.inv.hom.map_zero, detector.map_zero]

private def swapValue (m : M) : M := (m.2, m.1)
private def swap : N ⟶ N :=
  ModuleCat.ofHom
    { toFun := fun m => (m.2, m.1)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
private def φ : C ⟶ C :=
  coefficientComplexMap R ℤ M (rightCoefficientsMap R ℤ swap)

private lemma classIso_naturality :
    classIso.hom ≫ HomologicalComplex.homologyMap φ 1 = φ.f 1 ≫ classIso.hom := by
  have hc : HomologicalComplex.cyclesMap φ 1 ≫ cycleIso.hom =
      cycleIso.hom ≫ φ.f 1 :=
    HomologicalComplex.cyclesMap_i φ 1
  have hci : cycleIso.inv ≫ HomologicalComplex.cyclesMap φ 1 =
      φ.f 1 ≫ cycleIso.inv := by
    apply (cancel_mono cycleIso.hom).1
    calc
      (cycleIso.inv ≫ HomologicalComplex.cyclesMap φ 1) ≫ cycleIso.hom =
          cycleIso.inv ≫ (HomologicalComplex.cyclesMap φ 1 ≫ cycleIso.hom) :=
        Category.assoc _ _ _
      _ = cycleIso.inv ≫ (cycleIso.hom ≫ φ.f 1) := congrArg (fun t => cycleIso.inv ≫ t) hc
      _ = φ.f 1 := by
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (φ.f 1 ≫ cycleIso.inv) ≫ cycleIso.hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (cycleIso.inv ≫ C.homologyπ 1) ≫ HomologicalComplex.homologyMap φ 1 =
    φ.f 1 ≫ (cycleIso.inv ≫ C.homologyπ 1)
  calc
    _ = (cycleIso.inv ≫ HomologicalComplex.cyclesMap φ 1) ≫ C.homologyπ 1 := by
      rw [Category.assoc, HomologicalComplex.homologyπ_naturality]
      rw [← Category.assoc]
    _ = (φ.f 1 ≫ cycleIso.inv) ≫ C.homologyπ 1 :=
      congrArg (fun t => t ≫ C.homologyπ 1) hci
    _ = _ := Category.assoc _ _ _

private lemma class_map (m : M) :
    HomologicalComplex.homologyMap φ 1 (classOf m) = classOf (swapValue m) := by
  have h := congrArg (fun f : C.X 1 ⟶ C.homology 1 => f (z m)) classIso_naturality
  change HomologicalComplex.homologyMap φ 1 (classOf m) =
    classIso.hom ((φ.f 1).hom (z m)) at h
  have hswap : rightCoefficientsMap R ℤ swap m = swapValue m := rfl
  have hz : (φ.f 1).hom (z m) = z (swapValue m) := by
    change ((coefficientComplexMap R ℤ M (rightCoefficientsMap R ℤ swap)).f 1).hom
      (word ⊗ₜ[R] m) = word ⊗ₜ[R] swapValue m
    simpa only [hswap] using
      (coefficientComplexMap_f_tmul R ℤ M (rightCoefficientsMap R ℤ swap) 1 word m)
  rw [hz] at h
  exact h

private lemma torClass_map (m : M) :
    rightEnvelopingTorCoefficientMap R ℤ swap 1 (torClass m) =
      torClass (swapValue m) := by
  have h := congrArg (fun f : C.homology 1 ⟶ T => f (classOf m))
    (rightCoefficientHomologyIsoTor_ofProjective_naturality R ℤ swap 1)
  change comparison.hom (HomologicalComplex.homologyMap φ 1 (classOf m)) =
    rightEnvelopingTorCoefficientMap R ℤ swap 1 (torClass m) at h
  rw [class_map] at h
  exact h.symm

private def first : M := (1, 0)

example : Module.Projective R ℤ ∧ ¬ Module.Free R ℤ := ⟨inferInstance, notFree⟩

example : (2 : ℕ) • first = (0 : M) ∧ first ≠ (0 : M) := by
  constructor
  · change (2 : ℕ) • ((1, 0) : V) = 0
    decide
  · intro h
    exact one_ne_zero (congrArg Prod.fst h)

example : torDetector (torClass first) = ((1, 0) : M) := torDetector_class first

example : torClass first ≠ (0 : T) := by
  intro h
  have h0 := (torDetector_class first).symm.trans
    ((congrArg torDetector h).trans torDetector_zero)
  exact one_ne_zero (congrArg Prod.fst h0)

example :
    rightEnvelopingTorCoefficientMap R ℤ swap 1 (torClass first) =
      torClass ((0, 1) : M) :=
  torClass_map first

example : torDetector
    (rightEnvelopingTorCoefficientMap R ℤ swap 1 (torClass first)) = ((0, 1) : M) := by
  rw [torClass_map, torDetector_class]
  rfl

end MathlibExtTest.ProjectiveCoefficientComparison
