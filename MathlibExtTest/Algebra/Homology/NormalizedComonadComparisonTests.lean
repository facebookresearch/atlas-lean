/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Adjunction.ComonadIso
public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedComonadComparison
public import MathlibExt.CategoryTheory.Comonad.AdjunctionExtraDegeneracy
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.NormNum

/-!
# A native adjunction change on nonsplit polynomial residue bars

The F₃[X]-module F₃ is nonprojective and its residue augmentation is nonsplit. A natural
negative automorphism of scalar extension gives an actual transported adjunction and
comonad iso. Its bar map is negative in degree0 and positive in degree1. The source and
target units are formed independently from their respective adjunction units. The actual
normalized iso preserves their augmentation1, and both coefficient-two routes have value2.
Tensoring with the residue module fails to preserve the X injection, while the earned
comparison homotopy equivalence still gives a coefficient-mapped quasi-isomorphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open CategoryTheory.SimplicialObject.Augmented
open scoped Simplicial TensorProduct

namespace NormalizedComonadComparisonTests

private abbrev k := ZMod 3
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev R := Polynomial k
private abbrev evaluation : R →+* k := Polynomial.evalRingHom 0
private instance : Module R k := Module.compHom k evaluation
private abbrev C := ModuleCat.{0} R
private abbrev D := ModuleCat.{0} k
private abbrev M : C := ModuleCat.of R k
private abbrev Z : C := ModuleCat.of R R
private def m : M := 1
private abbrev F : C ⥤ D := ModuleCat.restrictScalars (Polynomial.C : k →+* R)
private abbrev E : D ⥤ C := ModuleCat.extendScalars (Polynomial.C : k →+* R)
private abbrev adj : E ⊣ F := ModuleCat.extendRestrictScalarsAdj (Polynomial.C : k →+* R)
private def negativeE : E ≅ E := NatIso.ofComponents
  (fun V => (LinearEquiv.neg R (E.obj V)).toModuleIso) (by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change -((E.map f).hom a) = (E.map f).hom (-a)
    exact (map_neg (E.map f).hom a).symm)
private def negativeF : F ≅ F := NatIso.ofComponents
  (fun V => (LinearEquiv.neg k (F.obj V)).toModuleIso) (by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change -((F.map f).hom a) = (F.map f).hom (-a)
    exact (map_neg (F.map f).hom a).symm)
private abbrev adj' := adj.ofNatIsoLeft negativeE
private abbrev G := adj.toComonad
private abbrev H := adj'.toComonad
private abbrev θ := adj.ofNatIsoLeftComonadIso negativeE
private abbrev P := Comonad.resolutionAugmented G M
private abbrev Q := Comonad.resolutionAugmented H M
private abbrev change := Comonad.resolutionChange θ.hom M
private abbrev normalizedIso := Comonad.normalizedResolutionIso θ M
private abbrev θRight := adj.ofNatIsoRightComonadIso negativeF
private abbrev θBoth := adj.ofNatIsoBothComonadIso negativeE negativeF
private theorem both_component (V : C) : θBoth.hom.app V = 𝟙 (G.obj V) := by
  rw [adj.ofNatIsoBothComonadIso_hom_app]
  change -(𝟙 (G.obj V)) ≫ E.map (-(𝟙 (F.obj V))) = 𝟙 (G.obj V)
  rw [E.map_neg, E.map_id]
  simp only [neg_comp, comp_neg, Category.id_comp, neg_neg]

private def residue : Z ⟶ M := ModuleCat.ofHom {
  toFun := evaluation
  map_add' := evaluation.map_add
  map_smul' := evaluation.map_mul }
private theorem residue_epi : Epi residue := (ModuleCat.epi_iff_surjective residue).2 (by
  intro a
  refine ⟨Polynomial.C a, ?_⟩
  exact Polynomial.eval_C)
private theorem x_torsion (a : M) : (Polynomial.X : R) • a = 0 := by
  change evaluation Polynomial.X * a = 0
  simp [evaluation]
private theorem nonsplit : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := by
  rintro ⟨s, hs⟩
  have h := s.hom.map_smul (Polynomial.X : R) m
  rw [x_torsion, map_zero] at h
  have hz : (Polynomial.X : R) * s.hom m = 0 := h.symm
  have hsm : s.hom m = 0 := (mul_eq_zero.1 hz).resolve_left Polynomial.X_ne_zero
  have hv := ConcreteCategory.congr_hom hs m
  change evaluation (s.hom m) = (1 : k) at hv
  rw [hsm, map_zero] at hv
  exact zero_ne_one hv
private theorem not_projective : ¬ Projective M := by
  intro h
  let _ : Projective M := h
  let _ : Epi residue := residue_epi
  exact nonsplit ⟨Projective.factorThru (𝟙 M) residue,
    Projective.factorThru_comp (𝟙 M) residue⟩

private instance : F.PreservesEpimorphisms where
  preserves f := (ModuleCat.epi_iff_surjective (F.map f)).2
    ((ModuleCat.epi_iff_surjective f).1 inferInstance)
private theorem restriction_exact (S : ShortComplex C) (hS : S.Exact) : (S.map F).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact hS
private instance : PreservesFiniteColimits F := by
  have h : PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
    ((CategoryTheory.Functor.exact_tfae F).out 2 4).mp restriction_exact
  exact h.2
private theorem rawG_projective (n : ℕ) : Projective (P.left.obj (op ⦋n⦌)) := by
  let V := F.obj ((Comonad.comonadPow G n).obj M)
  have hV : Projective V := ModuleCat.projective_of_free (Module.Basis.ofVectorSpace k V)
  rw [Comonad.resolutionAugmented_left, Comonad.resolutionBar_obj,
    Comonad.comonadPow_succ_obj_eq]
  exact adj.map_projective V hV
private theorem rawH_projective (n : ℕ) : Projective (Q.left.obj (op ⦋n⦌)) := by
  let V := F.obj ((Comonad.comonadPow H n).obj M)
  have hV : Projective V := ModuleCat.projective_of_free (Module.Basis.ofVectorSpace k V)
  rw [Comonad.resolutionAugmented_left, Comonad.resolutionBar_obj,
    Comonad.comonadPow_succ_obj_eq]
  exact adj'.map_projective V hV
private abbrev edG := adj.resolutionExtraDegeneracy M
private abbrev edH := adj'.resolutionExtraDegeneracy M

private def rawUnit : P.left.obj (op ⦋0⦌) :=
  (adj.unit.app (F.obj M)).hom (show F.obj M from m)
private def rawUnit' : Q.left.obj (op ⦋0⦌) :=
  (adj'.unit.app (F.obj M)).hom (show F.obj M from m)
private theorem rawUnit'_eq : rawUnit' = -rawUnit := by
  change (F.map (negativeE.hom.app (F.obj M))).hom
    ((adj.unit.app (F.obj M)).hom m) = -rawUnit
  have h : F.map (negativeE.hom.app (F.obj M)) = -(𝟙 (F.obj (G.obj M))) := by
    change F.map (-(𝟙 (G.obj M))) = -(𝟙 (F.obj (G.obj M)))
    rw [F.map_neg, F.map_id]
  exact ConcreteCategory.congr_hom h ((adj.unit.app (F.obj M)).hom (show F.obj M from m))
private theorem change_rawUnit : (change.left.app (op ⦋0⦌)).hom rawUnit = rawUnit' := by
  have h : change.left.app (op ⦋0⦌) = negativeE.hom.app (F.obj M) :=
    (Comonad.resolutionChange_left_app θ.hom M 0).trans
      ((Comonad.powerMap_one_app θ.hom M).trans
        (adj.ofNatIsoLeftComonadIso_hom_app negativeE M))
  have hv := ConcreteCategory.congr_hom h rawUnit
  change (change.left.app (op ⦋0⦌)).hom rawUnit = -rawUnit at hv
  exact hv.trans rawUnit'_eq.symm

private theorem change_degree_one : change.left.app (op ⦋1⦌) = 𝟙 (P.left.obj (op ⦋1⦌)) := by
  rw [Comonad.resolutionChange_left_app,
    Comonad.powerMap_succ_succ_app θ.hom 0 M]
  change θ.hom.app (G.obj M) ≫ H.map (θ.hom.app M) ≫ 𝟙 _ = 𝟙 _
  rw [adj.ofNatIsoLeftComonadIso_hom_app, adj.ofNatIsoLeftComonadIso_hom_app]
  change -(𝟙 (G.obj (G.obj M))) ≫ H.map (-(𝟙 (G.obj M))) ≫ 𝟙 _ = 𝟙 _
  let _ : (H : C ⥤ C).Additive := inferInstance
  rw [CategoryTheory.Functor.map_neg, CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [neg_comp, comp_neg, Category.id_comp, neg_neg]

private def rawDegreeOne : P.left.obj (op ⦋1⦌) := (edG.s 0).hom rawUnit
private theorem rawDegreeOne_face : (P.left.δ (0 : Fin 2)).hom rawDegreeOne = rawUnit := by
  have h := ConcreteCategory.congr_hom (edG.s_comp_δ₀ 0) rawUnit
  exact h
private theorem rawDegreeOne_ne_zero : rawDegreeOne ≠ 0 := by
  intro h
  have hv : rawUnit = 0 := rawDegreeOne_face.symm.trans
    ((congrArg (P.left.δ (0 : Fin 2)).hom h).trans (map_zero (P.left.δ (0 : Fin 2)).hom))
  have hu := ConcreteCategory.congr_hom (adj.right_triangle_components M) m
  change (P.hom.app (op ⦋0⦌)).hom rawUnit = m at hu
  have hz := (congrArg (P.hom.app (op ⦋0⦌)).hom hv).trans
    (map_zero (P.hom.app (op ⦋0⦌)).hom)
  have hzero := hz.symm.trans hu
  change (0 : k) = 1 at hzero
  exact zero_ne_one hzero

private def unitG : (NormalizedAugmentation.complex P).X 0 :=
  ((DoldKan.PInftyToNormalizedMooreComplex P.left).f 0).hom rawUnit
private def unitH : (NormalizedAugmentation.complex Q).X 0 :=
  ((DoldKan.PInftyToNormalizedMooreComplex Q.left).f 0).hom rawUnit'
private theorem projectionG : ((inclusionOfMooreComplexMap P.left).f 0).hom unitG = rawUnit := by
  let K := (alternatingFaceMapComplex C).obj P.left
  have h := congrArg (fun f : K ⟶ K => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap P.left)
  have h' : (DoldKan.PInftyToNormalizedMooreComplex P.left).f 0 ≫
      (inclusionOfMooreComplexMap P.left).f 0 = 𝟙 _ := by
    exact (HomologicalComplex.comp_f (DoldKan.PInftyToNormalizedMooreComplex P.left)
      (inclusionOfMooreComplexMap P.left) 0).symm.trans (h.trans DoldKan.PInfty_f_0)
  exact ConcreteCategory.congr_hom h' rawUnit
private theorem projectionH : ((inclusionOfMooreComplexMap Q.left).f 0).hom unitH = rawUnit' := by
  let K := (alternatingFaceMapComplex C).obj Q.left
  have h := congrArg (fun f : K ⟶ K => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap Q.left)
  have h' : (DoldKan.PInftyToNormalizedMooreComplex Q.left).f 0 ≫
      (inclusionOfMooreComplexMap Q.left).f 0 = 𝟙 _ := by
    exact (HomologicalComplex.comp_f (DoldKan.PInftyToNormalizedMooreComplex Q.left)
      (inclusionOfMooreComplexMap Q.left) 0).symm.trans (h.trans DoldKan.PInfty_f_0)
  exact ConcreteCategory.congr_hom h' rawUnit'
private theorem unitG_value : ((NormalizedAugmentation.augmentation P).f 0).hom unitG = m := by
  change (P.hom.app (op ⦋0⦌)).hom
    (((inclusionOfMooreComplexMap P.left).f 0).hom unitG) = m
  rw [projectionG]
  exact ConcreteCategory.congr_hom (adj.right_triangle_components M) m
private theorem unitH_value : ((NormalizedAugmentation.augmentation Q).f 0).hom unitH = m := by
  change (Q.hom.app (op ⦋0⦌)).hom
    (((inclusionOfMooreComplexMap Q.left).f 0).hom unitH) = m
  rw [projectionH]
  exact ConcreteCategory.congr_hom (adj'.right_triangle_components M) m

private theorem normalized_unit : (normalizedIso.hom.f 0).hom unitG = unitH := by
  have h := DoldKan.PInftyToNormalizedMooreComplex_naturality change.left
  have h₀ := congrArg (fun f : (alternatingFaceMapComplex C).obj P.left ⟶
      NormalizedAugmentation.complex Q => f.f 0) h
  have hv := ConcreteCategory.congr_hom h₀ rawUnit
  change ((DoldKan.PInftyToNormalizedMooreComplex Q.left).f 0).hom
      ((change.left.app (op ⦋0⦌)).hom rawUnit) =
    (normalizedIso.hom.f 0).hom unitG at hv
  rw [change_rawUnit] at hv
  exact hv.symm

private def twice : M ⟶ M := ModuleCat.ofHom ((2 : R) • (LinearMap.id : M →ₗ[R] M))
private theorem twice_m : twice.hom m = (2 : M) := by
  change evaluation (2 : R) * (1 : k) = 2
  rw [map_ofNat, mul_one]
private abbrev twiceG := (normalizedMooreComplex C).map (Comonad.resolutionHom G twice).left
private abbrev twiceH := (normalizedMooreComplex C).map (Comonad.resolutionHom H twice).left
private theorem coefficient_square : normalizedIso.hom ≫ twiceH = twiceG ≫ normalizedIso.hom :=
  Comonad.normalizedResolutionIso_naturality θ twice
private theorem source_twice_value :
    ((NormalizedAugmentation.augmentation P).f 0).hom ((twiceG.f 0).hom unitG) = (2 : M) := by
  have h := NormalizedAugmentation.augmentation_naturality (Comonad.resolutionHom G twice)
  have h₀ := congrArg (fun f : NormalizedAugmentation.complex P ⟶
      (ChainComplex.single₀ C).obj P.right => f.f 0) h
  have hv := ConcreteCategory.congr_hom h₀ unitG
  change ((NormalizedAugmentation.augmentation P).f 0).hom ((twiceG.f 0).hom unitG) =
    twice.hom (((NormalizedAugmentation.augmentation P).f 0).hom unitG) at hv
  rw [unitG_value] at hv
  exact hv.trans twice_m
private theorem target_twice_value :
    ((NormalizedAugmentation.augmentation Q).f 0).hom ((twiceH.f 0).hom unitH) = (2 : M) := by
  have h := NormalizedAugmentation.augmentation_naturality (Comonad.resolutionHom H twice)
  have h₀ := congrArg (fun f : NormalizedAugmentation.complex Q ⟶
      (ChainComplex.single₀ C).obj Q.right => f.f 0) h
  have hv := ConcreteCategory.congr_hom h₀ unitH
  change ((NormalizedAugmentation.augmentation Q).f 0).hom ((twiceH.f 0).hom unitH) =
    twice.hom (((NormalizedAugmentation.augmentation Q).f 0).hom unitH) at hv
  rw [unitH_value] at hv
  exact hv.trans twice_m

private def xMap : Z ⟶ Z := ModuleCat.ofHom ((Polynomial.X : R) • LinearMap.id)
private theorem xMap_mono : Mono xMap := (ModuleCat.mono_iff_injective xMap).2 (by
  intro a b h
  change (Polynomial.X : R) * a = Polynomial.X * b at h
  exact mul_left_cancel₀ Polynomial.X_ne_zero h)
private abbrev K := (ModuleCat.tensorBifunctorAt.{0, 0, 0} R).obj M
private def productPair : M →ₗ[R] M →ₗ[R] M where
  toFun a := {
    toFun b := a * b
    map_add' := mul_add a
    map_smul' := fun r b => by
      change a * (evaluation r * b) = evaluation r * (a * b)
      exact mul_left_comm a (evaluation r) b }
  map_add' a b := by
    apply LinearMap.ext
    intro c
    change (a + b) * c = a * c + b * c
    exact add_mul a b c
  map_smul' r a := by
    apply LinearMap.ext
    intro b
    change (evaluation r * a) * b = evaluation r * (a * b)
    exact mul_assoc (evaluation r) a b
private def productMap : M ⊗[R] M →ₗ[R] M := TensorProduct.lift productPair
private theorem productMap_tmul (a b : M) : productMap (a ⊗ₜ[R] b) = a * b :=
  TensorProduct.lift.tmul a b
private def tensorUnitG : ((K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (NormalizedAugmentation.complex P)).X 0 := m ⊗ₜ[R] unitG
private def tensorUnitH : ((K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (NormalizedAugmentation.complex Q)).X 0 := m ⊗ₜ[R] unitH
private def tensorDetectorG : ((K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (NormalizedAugmentation.complex P)).X 0 →ₗ[R] M :=
  productMap.comp (((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
    (NormalizedAugmentation.augmentation P)).f 0).hom
private def tensorDetectorH : ((K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (NormalizedAugmentation.complex Q)).X 0 →ₗ[R] M :=
  productMap.comp (((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
    (NormalizedAugmentation.augmentation Q)).f 0).hom
private theorem tensorUnitG_value : tensorDetectorG tensorUnitG = m := by
  change productMap (m ⊗ₜ[R] ((NormalizedAugmentation.augmentation P).f 0).hom unitG) = m
  simp only [unitG_value, productMap_tmul, m, one_mul]
private theorem tensorUnitH_value : tensorDetectorH tensorUnitH = m := by
  change productMap (m ⊗ₜ[R] ((NormalizedAugmentation.augmentation Q).f 0).hom unitH) = m
  simp only [unitH_value, productMap_tmul, m, one_mul]
private theorem tensor_unit_change :
    (((K.mapHomologicalComplex (ComplexShape.down ℕ)).map normalizedIso.hom).f 0).hom
      tensorUnitG = tensorUnitH := by
  change m ⊗ₜ[R] (normalizedIso.hom.f 0).hom unitG = m ⊗ₜ[R] unitH
  exact congrArg (fun a => m ⊗ₜ[R] a) normalized_unit
private def tensorCoefficientTwice : K ⟶ K where
  app V := ModuleCat.ofHom ((2 : R) • (LinearMap.id : K.obj V →ₗ[R] K.obj V))
  naturality f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (2 : R) • (K.map f).hom a = (K.map f).hom ((2 : R) • a)
    exact ((K.map f).hom.map_smul (2 : R) a).symm
private theorem tensor_coefficient_source_value :
    tensorDetectorG ((tensorCoefficientTwice.app ((NormalizedAugmentation.complex P).X 0)).hom
      tensorUnitG) = (2 : M) := by
  change tensorDetectorG ((2 : R) • tensorUnitG) = (2 : M)
  calc
    _ = (2 : R) • tensorDetectorG tensorUnitG := tensorDetectorG.map_smul _ _
    _ = (2 : R) • m := congrArg (fun a => (2 : R) • a) tensorUnitG_value
    _ = (2 : M) := twice_m
private theorem tensor_coefficient_target_value :
    tensorDetectorH ((tensorCoefficientTwice.app ((NormalizedAugmentation.complex Q).X 0)).hom
      tensorUnitH) = (2 : M) := by
  change tensorDetectorH ((2 : R) • tensorUnitH) = (2 : M)
  calc
    _ = (2 : R) • tensorDetectorH tensorUnitH := tensorDetectorH.map_smul _ _
    _ = (2 : R) • m := congrArg (fun a => (2 : R) • a) tensorUnitH_value
    _ = (2 : M) := twice_m

private theorem tensor_xMap_zero : K.map xMap = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  change a ⊗ₜ[R] ((Polynomial.X : R) • b) = 0
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', x_torsion, TensorProduct.zero_tmul]
private theorem tensor_not_preserves_mono : ¬ K.PreservesMonomorphisms := by
  intro h
  let _ : K.PreservesMonomorphisms := h
  let _ : Mono xMap := xMap_mono
  have hi := (ModuleCat.mono_iff_injective (K.map xMap)).1 inferInstance
  have he : (K.map xMap).hom (m ⊗ₜ[R] (1 : R)) = (K.map xMap).hom 0 := by
    have hz : (K.map xMap).hom (m ⊗ₜ[R] (1 : R)) = 0 :=
      ConcreteCategory.congr_hom tensor_xMap_zero (m ⊗ₜ[R] (1 : R))
    exact hz.trans (map_zero (K.map xMap).hom).symm
  have hz := hi he
  have hd := congrArg (TensorProduct.rid R M) hz
  rw [TensorProduct.rid_tmul, one_smul, map_zero] at hd
  change (1 : k) = 0 at hd
  exact one_ne_zero hd
private abbrev M₁ : ModuleCat.{1} R := ModuleCat.of R (ULift.{1} M)
private abbrev K₁ := (ModuleCat.tensorBifunctorAt.{0, 1, 0} R).obj M₁

example : ¬ Projective M := not_projective
example : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := nonsplit
example : rawUnit' = -rawUnit := rawUnit'_eq
example : (change.left.app (op ⦋0⦌)).hom rawUnit = rawUnit' := change_rawUnit
example : (change.left.app (op ⦋1⦌)).hom rawDegreeOne = rawDegreeOne ∧ rawDegreeOne ≠ 0 := by
  rw [change_degree_one]
  exact ⟨rfl, rawDegreeOne_ne_zero⟩
example : (normalizedIso.hom.f 0).hom unitG = unitH := normalized_unit
example : ((NormalizedAugmentation.augmentation Q).f 0).hom unitH = m := unitH_value
example : unitH ≠ 0 := by
  intro h
  have hv := unitH_value
  have hz := congrArg (((NormalizedAugmentation.augmentation Q).f 0).hom) h
  have hzero :=
    (hz.trans (map_zero ((NormalizedAugmentation.augmentation Q).f 0).hom)).symm.trans hv
  change (0 : k) = 1 at hzero
  exact zero_ne_one hzero
example : normalizedIso.hom ≫ twiceH = twiceG ≫ normalizedIso.hom := coefficient_square
example : ((NormalizedAugmentation.augmentation P).f 0).hom ((twiceG.f 0).hom unitG) = (2 : M) :=
  source_twice_value
example : ((NormalizedAugmentation.augmentation Q).f 0).hom ((twiceH.f 0).hom unitH) = (2 : M) :=
  target_twice_value
example : ¬ K.PreservesMonomorphisms := tensor_not_preserves_mono
example : QuasiIso ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map
    (Comonad.normalizedResolutionChange θ.hom M)) :=
  Comonad.mappedNormalizedResolutionChange_quasiIso F θ.hom M
    rawG_projective rawH_projective edG edH K
example : QuasiIso ((K₁.mapHomologicalComplex (ComplexShape.down ℕ)).map
    (Comonad.normalizedResolutionChange θ.hom M)) :=
  Comonad.mappedNormalizedResolutionChange_quasiIso F θ.hom M
    rawG_projective rawH_projective edG edH K₁
example : θBoth.hom.app M = 𝟙 (G.obj M) := both_component M
example : ((Comonad.resolutionChange θRight.hom M).left.app (op ⦋0⦌)).hom rawUnit = -rawUnit := by
  have h : (Comonad.resolutionChange θRight.hom M).left.app (op ⦋0⦌) = -(𝟙 (G.obj M)) := by
    calc
      _ = (Comonad.powerMap θRight.hom 1).app M :=
        Comonad.resolutionChange_left_app θRight.hom M 0
      _ = θRight.hom.app M := Comonad.powerMap_one_app _ _
      _ = E.map (negativeF.hom.app M) := adj.ofNatIsoRightComonadIso_hom_app negativeF M
      _ = -(𝟙 (G.obj M)) := by
        change E.map (-(𝟙 (F.obj M))) = -(𝟙 (G.obj M))
        rw [E.map_neg, E.map_id]
  exact ConcreteCategory.congr_hom h rawUnit
example : ((Comonad.resolutionChange θBoth.hom M).left.app (op ⦋0⦌)).hom rawUnit = rawUnit := by
  have h : (Comonad.resolutionChange θBoth.hom M).left.app (op ⦋0⦌) = 𝟙 (G.obj M) :=
    (Comonad.resolutionChange_left_app θBoth.hom M 0).trans
      ((Comonad.powerMap_one_app θBoth.hom M).trans (both_component M))
  exact ConcreteCategory.congr_hom h rawUnit
example : tensorDetectorG tensorUnitG = m := tensorUnitG_value
example : tensorDetectorH tensorUnitH = m := tensorUnitH_value
example : (((K.mapHomologicalComplex (ComplexShape.down ℕ)).map normalizedIso.hom).f 0).hom
    tensorUnitG = tensorUnitH := tensor_unit_change
example : tensorDetectorG ((tensorCoefficientTwice.app ((NormalizedAugmentation.complex P).X 0)).hom
    tensorUnitG) = (2 : M) := tensor_coefficient_source_value
example : tensorDetectorH ((tensorCoefficientTwice.app ((NormalizedAugmentation.complex Q).X 0)).hom
    ((((K.mapHomologicalComplex (ComplexShape.down ℕ)).map normalizedIso.hom).f 0).hom
      tensorUnitG)) = (2 : M) :=
  (congrArg (fun a => tensorDetectorH
    ((tensorCoefficientTwice.app ((NormalizedAugmentation.complex Q).X 0)).hom a))
      tensor_unit_change).trans tensor_coefficient_target_value
example : (2 : M) ≠ 0 := by
  change (2 : k) ≠ 0
  norm_num
example : HomologicalComplex.homologyMap
      ((tensorCoefficientTwice.mapHomologicalComplex (ComplexShape.down ℕ)).app
        (NormalizedAugmentation.complex P)) 0 ≫
    (Comonad.mappedNormalizedResolutionComparisonHomologyIso F θ.hom M
      rawG_projective rawH_projective edG edH K 0).hom =
  (Comonad.mappedNormalizedResolutionComparisonHomologyIso F θ.hom M
      rawG_projective rawH_projective edG edH K 0).hom ≫
    HomologicalComplex.homologyMap
      ((tensorCoefficientTwice.mapHomologicalComplex (ComplexShape.down ℕ)).app
        (NormalizedAugmentation.complex Q)) 0 :=
  Comonad.mappedNormalizedResolutionComparisonHomologyIso_coefficient_hom F θ.hom M
    rawG_projective rawH_projective edG edH tensorCoefficientTwice 0
example : ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map normalizedIso.hom) ≫
      Comonad.coefficientNormalizedResolutionAugmentation K H M =
    Comonad.coefficientNormalizedResolutionAugmentation K G M :=
  Comonad.coefficientNormalizedResolutionAugmentation_change K θ.hom M

end NormalizedComonadComparisonTests

end
