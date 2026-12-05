/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.Hochschild.AugmentedHochschildCoefficients
import MathlibExt.Algebra.Homology.Hochschild.ProperShuffleAugmentedRetract
import MathlibExt.Algebra.Homology.Hochschild.ProperShuffleEulerianNaturality
import MathlibExt.Algebra.Homology.Hochschild.CanonicalProperShuffleCotangentComparison
import MathlibExt.AlgebraicTopology.AugmentedChainTotal
import MathlibExt.Algebra.Homology.Hochschild.ProperShuffleCotangentAQTarget
import MathlibExt.AlgebraicTopology.DoldKan.AdditiveNormalization
import Mathlib.Algebra.Polynomial.Derivative
meta import Mathlib.Tactic.NormNum

/-!
# Concrete augmented coefficient and proper-shuffle comparisons

For B = ℚ[X] and M = ℚ with X acting as 1, let P = B[T] be augmented by T ↦ 1.
The coefficient augmentation retains the coefficient of 1 ⊗ T. The Eulerian section and
projection split its actual quotient class and commute with T ↦ T². The same setting
instantiates the canonical polynomial total comparison. A constant augmented chain diagram
retains the nonzero coefficient 1 under its bicomplex and total augmentations.

On the mixed bidegree (1,2) of a constant two-term identity complex, the total differential
has independent coordinates (1,−1). The actual degree-zero differential tensor with
coefficient 1 passes through additive normalization, the alternating-face comparison,
and their homology maps, including compatibility with doubling the coefficient module.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open ModuleCat.Algebra.Hochschild.Symmetric
open ModuleCat.Algebra.Hochschild.Symmetric.RationalProperShuffle
open ModuleCat.Algebra.Hochschild.Symmetric.RationalProperShuffle.AugmentedAlgebra
open scoped TensorProduct Simplicial ZeroObject

namespace ProperCotangentAugmentedTests

private abbrev k := ℚ
private abbrev R := Polynomial k
private abbrev P := Polynomial R
private abbrev B : CommAlgCat.{0} k := CommAlgCat.of k R
private abbrev evalB : R →ₐ[k] ℚ := Polynomial.aeval (1 : k)
private abbrev evalT : P →ₐ[R] R := Polynomial.aeval (1 : R)
private abbrev phiB : P →ₐ[R] P := Polynomial.aeval ((Polynomial.X : P) ^ 2)
private abbrev phi : P →ₐ[k] P := phiB.restrictScalars k
private abbrev ε : P →ₐ[k] R := evalT.restrictScalars k
private abbrev U : Over B := Over.mk (CommAlgCat.ofHom ε)
private abbrev T : P := Polynomial.X

private lemma augmented_square : evalT.comp phiB = evalT := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, phiB, Polynomial.aeval_X, map_pow, one_pow]

private def f : U ⟶ U := Over.homMk (CommAlgCat.ofHom phi) (by
  apply CommAlgCat.hom_ext
  change (evalT.comp phiB).restrictScalars k = evalT.restrictScalars k
  exact congrArg (fun g : P →ₐ[R] R => g.restrictScalars k) augmented_square)

local instance : Module R ℚ := Module.compHom ℚ evalB.toRingHom
local instance : IsScalarTower k R ℚ where
  smul_assoc r b m := by
    change evalB (r • b) * m = r * (evalB b * m)
    rw [map_smul]
    exact mul_assoc r (evalB b) m
local instance : SMulCommClass k R ℚ where
  smul_comm r b m := mul_left_comm r (evalB b) m
local instance : Module P ℚ := coefficientModule k B ℚ U
local instance : IsScalarTower k P ℚ := coefficientTower k B ℚ U
local instance : SMulCommClass k P ℚ := coefficientCommutes k B ℚ U

attribute [local instance] coefficientModule coefficientCommutes coefficientTower

private abbrev HC := (AugmentedCoefficients.functor k B ℚ).obj U
private abbrev QC := (fullQuotientFunctor k B ℚ).obj U
private abbrev π := (fullProjectionNat k B ℚ).app U
private abbrev s := (fullSectionNat k B ℚ).app U
private def word (p : P) : HC.X 1 :=
  (1 : ℚ) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => p)
private def wordClass (p : P) : QC.X 1 := (π.f 1).hom (word p)
private def terminalWord : (AugmentedCoefficients.terminalComplex k B ℚ).X 1 :=
  (1 : ℚ) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (1 : B))

private lemma terminal_T :
    (AugmentedCoefficients.toTerminal k B U).left.hom T = (1 : B) := by
  change evalT (Polynomial.X : P) = (1 : R)
  exact Polynomial.aeval_X _

private lemma coefficient_augmentation_value :
    (((AugmentedCoefficients.augmentationNat k B ℚ).app U).f 1).hom (word T) =
      terminalWord := by
  change ((AugmentedCoefficients.map k B ℚ
    (AugmentedCoefficients.toTerminal k B U)).f 1).hom
      ((1 : ℚ) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => T)) =
        (1 : ℚ) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (1 : B))
  simpa only [terminal_T] using AugmentedCoefficients.map_tprod k B ℚ
    (AugmentedCoefficients.toTerminal k B U) 1 1 (fun _ : Fin 1 => T)

example : (((AugmentedCoefficients.augmentationNat k B ℚ).app U).f 1).hom (word T) =
    terminalWord := coefficient_augmentation_value

private abbrev algebraDiagram : Over ((SimplicialObject.const (CommAlgCat.{0} k)).obj B) :=
  Over.mk ((SimplicialObject.const (CommAlgCat.{0} k)).map U.hom)

example : (((AugmentedCoefficients.simplicialAugmentation k B ℚ algebraDiagram).app
    (op ⦋0⦌)).f 1).hom (word T) = terminalWord := by
  change (((AugmentedCoefficients.augmentationNat k B ℚ).app U).f 1).hom (word T) = _
  exact coefficient_augmentation_value

example : (π.f 1).hom ((s.f 1).hom (wordClass T)) = wordClass T := by
  have h : s ≫ π = 𝟙 QC := congrArg
    (fun η : fullQuotientFunctor k B ℚ ⟶ fullQuotientFunctor k B ℚ => η.app U)
      (fullFunctorRetract k B ℚ).retract
  have hn : s.f 1 ≫ π.f 1 = 𝟙 (QC.X 1) :=
    congrArg (fun ψ : QC ⟶ QC => ψ.f 1) h
  have hv := ConcreteCategory.congr_hom hn (wordClass T)
  exact hv

private abbrev β := chainMap k f.left.hom (LinearMap.id : ℚ →ₗ[k] ℚ)
  (coefficientCompatibility k B ℚ f)
private abbrev Γ := originalAlgebraCoefficientChainMap k f.left.hom
  (LinearMap.id : ℚ →ₗ[k] ℚ) (coefficientCompatibility k B ℚ f)
private abbrev mapR := mapRetract k f.left.hom (LinearMap.id : ℚ →ₗ[k] ℚ)
  (coefficientCompatibility k B ℚ f)

example : (Γ.f 1).hom ((mapR.i.left.f 1).hom (wordClass T)) =
    (mapR.i.right.f 1).hom ((β.f 1).hom (wordClass T)) := by
  have h : mapR.i.left ≫ Γ = β ≫ mapR.i.right := mapR.i_w
  have hn := congrArg (fun ψ : QC ⟶ HC => ψ.f 1) h
  exact ConcreteCategory.congr_hom hn (wordClass T)

private abbrev quotientDiagram := positiveQuotientAugmented k B ℚ algebraDiagram
private abbrev hochschildDiagram := positiveHochschildAugmented k B ℚ algebraDiagram
private abbrev augmentedR := positiveAugmentedRetract k B ℚ algebraDiagram
private def positiveClass : (quotientDiagram.left.obj (op ⦋0⦌)).X 0 := wordClass T

example : quotientDiagram.left = simplicialDiagram k B ℚ algebraDiagram := rfl

example : ((augmentedR.r.left.app (op ⦋0⦌)).f 0).hom
    (((augmentedR.i.left.app (op ⦋0⦌)).f 0).hom positiveClass) = positiveClass := by
  have h : augmentedR.i.left ≫ augmentedR.r.left = 𝟙 quotientDiagram.left :=
    congrArg (fun ψ : quotientDiagram ⟶ quotientDiagram => ψ.left) augmentedR.retract
  have hn := congrArg
    (fun η : quotientDiagram.left ⟶ quotientDiagram.left => (η.app (op ⦋0⦌)).f 0) h
  exact ConcreteCategory.congr_hom hn positiveClass

example : QuasiIso (Canonical.totalMap k B ℚ) := inferInstance

example (x : (Canonical.totalComplex k B ℚ).homology 0) :
    (Canonical.totalHomologyIso k B ℚ 0).inv.hom
      ((Canonical.totalHomologyIso k B ℚ 0).hom.hom x) = x := by
  exact ConcreteCategory.congr_hom (Canonical.totalHomologyIso k B ℚ 0).hom_inv_id x

private abbrev C := ModuleCat.{0} k
private abbrev V : C := ModuleCat.of k k
private abbrev K := (ChainComplex.single₀ C).obj V
private def constantDiagram : SimplicialObject.Augmented (ChainComplex C ℕ) where
  left := (SimplicialObject.const (ChainComplex C ℕ)).obj K
  right := K
  hom := 𝟙 _
private abbrev bicomplex := (augmentedChainBicomplexFunctor C).obj constantDiagram
private abbrev total := (augmentedChainTotalFunctor C).obj constantDiagram
private abbrev augmentation := (augmentedChainTotalAugmentation C).app constantDiagram
private abbrev inclusion : (bicomplex.X 0).X 0 ⟶ total.X 0 :=
  bicomplex.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl
private def point : (bicomplex.X 0).X 0 := (1 : k)
private def totalPoint : total.X 0 := inclusion.hom point

private lemma bicomplex_component :
    (((augmentedChainBicomplexAugmentation C).app constantDiagram).f 0).f 0 = 𝟙 V := by
  change (augmentedChainHorizontalAugmentation C constantDiagram 0).f 0 = 𝟙 V
  rw [augmentedChainHorizontalAugmentation_f_zero]
  rfl

example : ((((augmentedChainBicomplexAugmentation C).app constantDiagram).f 0).f 0).hom
    point = (1 : k) := ConcreteCategory.congr_hom bicomplex_component point

private lemma total_component : inclusion ≫ augmentation.f 0 = 𝟙 V := by
  change bicomplex.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl ≫
    (HomologicalComplex₂.totalAugmentationDownNat
      ((augmentedChainBicomplexAugmentation C).app constantDiagram)).f 0 = _
  rw [HomologicalComplex₂.ιTotal_comp_totalAugmentationDownNat_zero]
  change (augmentedChainHorizontalAugmentation C constantDiagram 0).f 0 ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (K.X 0)).hom = 𝟙 V
  rw [augmentedChainHorizontalAugmentation_f_zero, ChainComplex.single₀ObjXSelf]
  rfl

example : (augmentation.f 0).hom totalPoint = (1 : k) := by
  exact ConcreteCategory.congr_hom total_component point

private abbrev totalR := augmentedChainTotalAugmentation_retract C augmentedR
private def terminalClass : quotientDiagram.right.X 0 :=
  (((positiveProjectionNat k B ℚ).app (terminal k B)).f 0).hom
    ((1 : ℚ) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (Polynomial.X : R)))

example : (totalR.r.right.f 0).hom ((totalR.i.right.f 0).hom terminalClass) =
    terminalClass := by
  have h : totalR.i.right ≫ totalR.r.right = 𝟙 quotientDiagram.right :=
    congrArg (fun ψ : Arrow.mk ((augmentedChainTotalAugmentation C).app quotientDiagram) ⟶
      Arrow.mk ((augmentedChainTotalAugmentation C).app quotientDiagram) => ψ.right) totalR.retract
  have hn := congrArg (fun ψ : quotientDiagram.right ⟶ quotientDiagram.right => ψ.f 0) h
  exact ConcreteCategory.congr_hom hn terminalClass

namespace SignedTotal

private abbrev K : ChainComplex C ℕ :=
  ChainComplex.mk V V 0 (𝟙 V) 0 (by simp) (fun S => ⟨0, 0, by simp⟩)
private def diagram : SimplicialObject.Augmented (ChainComplex C ℕ) where
  left := (SimplicialObject.const (ChainComplex C ℕ)).obj K
  right := K
  hom := 𝟙 _
private abbrev bicomplex := (augmentedChainBicomplexFunctor C).obj diagram
private abbrev total := (augmentedChainTotalFunctor C).obj diagram
private abbrev i12 : V ⟶ total.X 3 := bicomplex.ιTotal (.down ℕ) 1 2 3 rfl
private abbrev i02 : V ⟶ total.X 2 := bicomplex.ιTotal (.down ℕ) 0 2 2 rfl
private abbrev i11 : V ⟶ total.X 2 := bicomplex.ιTotal (.down ℕ) 1 1 2 rfl

private lemma chain_d : (bicomplex.d 1 0).f 2 = 𝟙 V := by
  change K.d 1 0 = 𝟙 V
  exact ChainComplex.mk_d_1_0 _ _ _ _ _ _ _
private lemma simplicial_d : (bicomplex.X 1).d 2 1 = 𝟙 V := by
  change (∑ i : Fin 3, (-1 : ℤ) ^ i.val • (𝟙 K : K ⟶ K)).f 1 = 𝟙 V
  have h : (∑ i : Fin 3, (-1 : ℤ) ^ i.val • (𝟙 K : K ⟶ K)) = 𝟙 K := by
    norm_num [Fin.sum_univ_succ]
  exact congrArg (fun f : K ⟶ K => f.f 1) h
private lemma boundary_component : i12 ≫ total.d 3 2 = i02 - i11 := by
  change bicomplex.ιTotal (.down ℕ) 1 2 3 rfl ≫
    (bicomplex.total (.down ℕ)).d 3 2 = i02 - i11
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [bicomplex.d₁_eq (.down ℕ) (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 2 2 rfl,
    bicomplex.d₂_eq (.down ℕ) 1 (show (ComplexShape.down ℕ).Rel 2 1 from rfl) 2 rfl]
  have h1 : ComplexShape.ε₁ (.down ℕ) (.down ℕ) (.down ℕ) (1, 2) = (1 : ℤˣ) := rfl
  have h2 : ComplexShape.ε₂ (.down ℕ) (.down ℕ) (.down ℕ) (1, 2) = (-1 : ℤˣ) := rfl
  simp only [h1, h2, chain_d, simplicial_d, Category.id_comp, one_smul,
    Units.neg_smul, sub_eq_add_neg]

private def first : total.X 2 ⟶ V :=
  bicomplex.totalDesc (fun q _ _ => if h : q = 0 then eqToHom (by subst q; rfl) else 0)
private def second : total.X 2 ⟶ V :=
  bicomplex.totalDesc (fun q _ _ => if h : q = 1 then eqToHom (by subst q; rfl) else 0)
private lemma i02_first : i02 ≫ first = 𝟙 V := by
  change bicomplex.ιTotal (.down ℕ) 0 2 2 rfl ≫ bicomplex.totalDesc _ = 𝟙 V
  rw [bicomplex.ι_totalDesc]
  simp <;> rfl
private lemma i11_first : i11 ≫ first = 0 := by
  change bicomplex.ιTotal (.down ℕ) 1 1 2 rfl ≫ bicomplex.totalDesc _ = 0
  rw [bicomplex.ι_totalDesc]
  simp
private lemma i02_second : i02 ≫ second = 0 := by
  change bicomplex.ιTotal (.down ℕ) 0 2 2 rfl ≫ bicomplex.totalDesc _ = 0
  rw [bicomplex.ι_totalDesc]
  simp
private lemma i11_second : i11 ≫ second = 𝟙 V := by
  change bicomplex.ιTotal (.down ℕ) 1 1 2 rfl ≫ bicomplex.totalDesc _ = 𝟙 V
  rw [bicomplex.ι_totalDesc]
  simp <;> rfl

example : (total.d 3 2).hom (i12.hom (1 : k)) =
    i02.hom (1 : k) - i11.hom (1 : k) := by
  exact ConcreteCategory.congr_hom boundary_component (1 : k)
example : (first.hom ((total.d 3 2).hom (i12.hom (1 : k))),
    second.hom ((total.d 3 2).hom (i12.hom (1 : k)))) = ((1 : k), (-1 : k)) := by
  have h0 : i12 ≫ total.d 3 2 ≫ first = 𝟙 V := by
    rw [← Category.assoc, boundary_component, Preadditive.sub_comp,
      i02_first, i11_first, sub_zero]
  have h1 : i12 ≫ total.d 3 2 ≫ second = -𝟙 V := by
    rw [← Category.assoc, boundary_component, Preadditive.sub_comp,
      i02_second, i11_second, zero_sub]
  exact Prod.ext (ConcreteCategory.congr_hom h0 (1 : k))
    (ConcreteCategory.congr_hom h1 (1 : k))

end SignedTotal

namespace Normalization

private abbrev Native := canonicalNativeCotangentDiagram k B
private abbrev F := coefficientGroundFunctor k B ℚ
private abbrev Y := simplicialCotangentDiagram k B ℚ (Canonical.resolution k B)
private abbrev P₀ : Over B :=
  (Over.lift (Canonical.resolution k B).left (Canonical.resolution k B).hom).obj (op ⦋0⦌)
local instance : Algebra P₀.left B := CommAlgCat.cotangentAlgebra k B P₀
local instance : IsScalarTower k P₀.left B := CommAlgCat.cotangentScalarTower k B P₀
local instance : Module P₀.left ℚ := coefficientModule k B ℚ P₀
local instance : IsScalarTower k P₀.left ℚ := coefficientTower k B ℚ P₀
local instance : SMulCommClass k P₀.left ℚ := coefficientCommutes k B ℚ P₀
private def generator : P₀.left :=
  (CommAlgCat.polynomialResolutionObjIso k B 0).inv.hom (MvPolynomial.X (Polynomial.X : R))
private abbrev G := canonicalGroundCoefficientComplex k B ℚ
private abbrev A := (alternatingFaceMapComplex C).obj Y
private abbrev E := canonicalCoefficientNormalizationIso k B ℚ
private abbrev H := canonicalCoefficientAlternatingHomotopyEquiv k B ℚ
private abbrev j := (inclusionOfMooreComplexMap Y).f 0
private abbrev p := (DoldKan.PInftyToNormalizedMooreComplex Native).f 0
private abbrev t := (simplicialNativeCotangentIso k B ℚ (Canonical.resolution k B)).hom
private def raw : F.obj (Native.obj (op ⦋0⦌)) :=
  (1 : ℚ) ⊗ₜ[B] ((1 : B) ⊗ₜ[P₀.left] KaehlerDifferential.D k P₀.left generator)
private def groundPoint : G.X 0 := (F.map p).hom raw
private def targetPoint : A.X 0 :=
  ULift.up ((1 : ℚ) ⊗ₜ[P₀.left] KaehlerDifferential.D k P₀.left generator)

private lemma projection_inclusion_zero {D : Type*} [Category* D] [Abelian D]
    (X : SimplicialObject D) :
    (DoldKan.PInftyToNormalizedMooreComplex X).f 0 ≫
      (inclusionOfMooreComplexMap X).f 0 = 𝟙 (X.obj (op ⦋0⦌)) := by
  have h := congrArg
    (fun f : (alternatingFaceMapComplex D).obj X ⟶ (alternatingFaceMapComplex D).obj X =>
      f.f 0) (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap X)
  convert h using 1 <;> rfl

private lemma normalization_inclusion : E.hom.f 0 ≫ j =
    F.map ((inclusionOfMooreComplexMap Native).f 0) ≫ t.app (op ⦋0⦌) := by
  have hn : ((normalizedMooreComplex C).map t).f 0 ≫ j =
      (inclusionOfMooreComplexMap (Native ⋙ F)).f 0 ≫ t.app (op ⦋0⦌) := by
    have h := congrArg
      (fun f : (normalizedMooreComplex C).obj (Native ⋙ F) ⟶ A => f.f 0)
      ((inclusionOfMooreComplex C).naturality t)
    exact h
  have hm : (((NormalizedQuotient.mooreCompMapIso F).app Native).hom.f 0) ≫
      (inclusionOfMooreComplexMap (Native ⋙ F)).f 0 =
        F.map ((inclusionOfMooreComplexMap Native).f 0) := by
    have h := congrArg
      (fun f : (F.mapHomologicalComplex (.down ℕ)).obj
          ((normalizedMooreComplex (ModuleCat B)).obj Native) ⟶
          (alternatingFaceMapComplex C).obj (Native ⋙ F) => f.f 0)
      (NormalizedQuotient.mooreCompMapIso_hom_inclusion F Native)
    change (((NormalizedQuotient.mooreCompMapIso F).app Native).hom.f 0) ≫
      (inclusionOfMooreComplexMap (Native ⋙ F)).f 0 =
        F.map ((inclusionOfMooreComplexMap Native).f 0) ≫ 𝟙 _ at h
    exact h.trans (Category.comp_id _)
  calc
    E.hom.f 0 ≫ j =
        ((((NormalizedQuotient.mooreCompMapIso F).app Native).hom.f 0) ≫
          ((normalizedMooreComplex C).map t).f 0) ≫ j := by
      exact congrArg (fun q => q ≫ j)
        (Category.id_comp
          ((((NormalizedQuotient.mooreCompMapIso F).app Native).hom.f 0) ≫
            ((normalizedMooreComplex C).map t).f 0))
    _ = (((NormalizedQuotient.mooreCompMapIso F).app Native).hom.f 0) ≫
        (((normalizedMooreComplex C).map t).f 0 ≫ j) := Category.assoc _ _ _
    _ = (((NormalizedQuotient.mooreCompMapIso F).app Native).hom.f 0) ≫
        ((inclusionOfMooreComplexMap (Native ⋙ F)).f 0 ≫ t.app (op ⦋0⦌)) :=
      congrArg (fun q => (((NormalizedQuotient.mooreCompMapIso F).app Native).hom.f 0) ≫ q) hn
    _ = ((((NormalizedQuotient.mooreCompMapIso F).app Native).hom.f 0) ≫
        (inclusionOfMooreComplexMap (Native ⋙ F)).f 0) ≫ t.app (op ⦋0⦌) :=
      (Category.assoc _ _ _).symm
    _ = F.map ((inclusionOfMooreComplexMap Native).f 0) ≫ t.app (op ⦋0⦌) :=
      congrArg (fun q => q ≫ t.app (op ⦋0⦌)) hm

private lemma normalization_value : j.hom ((E.hom.f 0).hom groundPoint) = targetPoint := by
  have hp : F.map p ≫ F.map ((inclusionOfMooreComplexMap Native).f 0) = 𝟙 _ := by
    exact (F.map_comp p ((inclusionOfMooreComplexMap Native).f 0)).symm.trans
      ((congrArg F.map (projection_inclusion_zero Native)).trans (F.map_id _))
  have h := ConcreteCategory.congr_hom normalization_inclusion groundPoint
  have hv := ConcreteCategory.congr_hom hp raw
  have hd : (t.app (op ⦋0⦌)).hom raw = targetPoint :=
    nativeCoefficientLevelIso_one_D k B ℚ P₀ 1 generator
  exact h.trans ((congrArg (t.app (op ⦋0⦌)).hom hv).trans hd)
private lemma homotopy_value : (H.hom.f 0).hom groundPoint = targetPoint := by
  have h := congrArg (fun f : G ⟶ A => f.f 0)
    (canonicalCoefficientAlternatingHomotopyEquiv_hom k B ℚ)
  rw [h]
  exact normalization_value

example : j.hom ((E.hom.f 0).hom groundPoint) = targetPoint := normalization_value
example : (H.hom.f 0).hom groundPoint = targetPoint := homotopy_value

private def class₀ (K : ChainComplex C ℕ) (x : K.X 0) : K.homology 0 :=
  (K.homologyπ 0).hom (K.cycles₀Iso.inv.hom x)
private lemma class₀_map {K L : ChainComplex C ℕ} (f : K ⟶ L) (x : K.X 0) :
    (HomologicalComplex.homologyMap f 0).hom (class₀ K x) = class₀ L ((f.f 0).hom x) := by
  have hc : K.cycles₀Iso.inv ≫ HomologicalComplex.cyclesMap f 0 =
      f.f 0 ≫ L.cycles₀Iso.inv := by
    apply (cancel_mono L.cycles₀Iso.hom).mp
    change (K.cycles₀Iso.inv ≫ HomologicalComplex.cyclesMap f 0) ≫ L.iCycles 0 =
      (f.f 0 ≫ L.cycles₀Iso.inv) ≫ L.iCycles 0
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc]
    change (K.cycles₀Iso.inv ≫ K.cycles₀Iso.hom) ≫ f.f 0 =
      (f.f 0 ≫ L.cycles₀Iso.inv) ≫ L.cycles₀Iso.hom
    rw [Iso.inv_hom_id, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h : (K.cycles₀Iso.inv ≫ K.homologyπ 0) ≫ HomologicalComplex.homologyMap f 0 =
      f.f 0 ≫ (L.cycles₀Iso.inv ≫ L.homologyπ 0) := by
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
      ← Category.assoc, hc, Category.assoc]
  exact ConcreteCategory.congr_hom h x

example : (canonicalCoefficientAlternatingHomologyIso k B ℚ 0).hom.hom
    (class₀ G groundPoint) = class₀ A targetPoint := by
  change (HomologicalComplex.homologyMap H.hom 0).hom (class₀ G groundPoint) = _
  exact (class₀_map H.hom groundPoint).trans (congrArg (class₀ A) homotopy_value)

private abbrev NativeComplex :=
  (CommAlgCat.cotangentCoefficientComplexFunctor k B).obj (ModuleCat.of B ℚ)
private abbrev twice : ModuleCat.of B ℚ ⟶ ModuleCat.of B ℚ := (2 : ℕ) • 𝟙 _
private abbrev nativeTwice : NativeComplex ⟶ NativeComplex :=
  (CommAlgCat.cotangentCoefficientComplexFunctor k B).map twice
private abbrev restrict := ModuleCat.restrictScalars (algebraMap k B)
private abbrev groundTwice : G ⟶ G := (restrict.mapHomologicalComplex (.down ℕ)).map nativeTwice

example : (canonicalGroundAndreQuillenHomologyIso k B ℚ 0).hom.hom
    ((HomologicalComplex.homologyMap groundTwice 0).hom (class₀ G groundPoint)) =
      (restrict.map (CommAlgCat.andreQuillenHomologyMap k B twice 0)).hom
        ((canonicalGroundAndreQuillenHomologyIso k B ℚ 0).hom.hom (class₀ G groundPoint)) := by
  have h := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} B) (.down ℕ) 0).map nativeTwice)
    restrict
  change HomologicalComplex.homologyMap groundTwice 0 ≫
      (canonicalGroundAndreQuillenHomologyIso k B ℚ 0).hom =
    (canonicalGroundAndreQuillenHomologyIso k B ℚ 0).hom ≫
      restrict.map (CommAlgCat.andreQuillenHomologyMap k B twice 0) at h
  exact ConcreteCategory.congr_hom h (class₀ G groundPoint)

end Normalization


end ProperCotangentAugmentedTests
