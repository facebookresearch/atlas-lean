/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Comonad.BarResolution
public import MathlibExt.CategoryTheory.Adjunction.ComonadSquare
public import MathlibExt.CategoryTheory.Comonad.BarFunctorSquare
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Abel
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Nonflat polynomial evaluation in an actual adjunction square

Evaluation F₃[X]→F₃ defines the coefficient functor. The residue module has X-torsion,
evaluation has no module section, and the target is neither projective nor flat.
The source adjunction is native polynomial extension/restriction; the target adjunction
is native extension/restriction along the identity. Their left square is the canonical
scalar-extension composition isomorphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped TensorProduct ChangeOfRings Simplicial

namespace NormalizedBarScalarSquareTests

private abbrev k := ZMod 3
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev R := Polynomial k
private abbrev evaluation : R →+* k := Polynomial.evalRingHom 0
private instance : Module R k := Module.compHom k evaluation
private abbrev C := ModuleCat.{0} R
private abbrev D := ModuleCat.{0} k
private abbrev M : C := ModuleCat.of R k
private abbrev Z : C := ModuleCat.of R R
private abbrev L : D ⥤ C := ModuleCat.extendScalars (Polynomial.C : k →+* R)
private abbrev U : C ⥤ D := ModuleCat.restrictScalars (Polynomial.C : k →+* R)
private abbrev F : C ⥤ D := ModuleCat.extendScalars evaluation
private abbrev L' : D ⥤ D := ModuleCat.extendScalars (RingHom.id k)
private abbrev U' : D ⥤ D := ModuleCat.restrictScalars (RingHom.id k)
private abbrev a : L ⊣ U := ModuleCat.extendRestrictScalarsAdj (Polynomial.C : k →+* R)
private abbrev b : L' ⊣ U' := ModuleCat.extendRestrictScalarsAdj (RingHom.id k)
private abbrev G := a.toComonad
private abbrev H := b.toComonad
private abbrev P := Comonad.resolutionAugmented G M
private abbrev cEval : F ⊣ ModuleCat.restrictScalars evaluation :=
  ModuleCat.extendRestrictScalarsAdj evaluation
private instance : L.Additive := a.left_adjoint_additive
private instance : L'.Additive := b.left_adjoint_additive
private instance : F.Additive := cEval.left_adjoint_additive
private instance : G.toFunctor.Additive := inferInstanceAs (U ⋙ L).Additive
private instance : H.toFunctor.Additive := inferInstanceAs (U' ⋙ L').Additive
private abbrev V₀ : C := G.obj M
private abbrev V₁ : C := G.obj V₀
private abbrev V₂ : C := G.obj V₁

private def residue : Z ⟶ M := ModuleCat.ofHom {
  toFun := evaluation
  map_add' := evaluation.map_add
  map_smul' := evaluation.map_mul }

private theorem residue_epi : Epi residue := (ModuleCat.epi_iff_surjective residue).2 (by
  intro x
  exact ⟨Polynomial.C x, Polynomial.eval_C⟩)

private theorem X_torsion : (Polynomial.X : R) • (1 : M) = 0 := by
  change evaluation Polynomial.X * (1 : k) = 0
  simp [evaluation]

private theorem residue_nonsplit : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := by
  rintro ⟨s, hs⟩
  have h := s.hom.map_smul (Polynomial.X : R) (1 : M)
  rw [X_torsion, map_zero] at h
  have hz : (Polynomial.X : R) * s.hom (1 : M) = 0 := h.symm
  have h₀ : s.hom (1 : M) = 0 := (mul_eq_zero.1 hz).resolve_left Polynomial.X_ne_zero
  have hv := ConcreteCategory.congr_hom hs (1 : M)
  change evaluation (s.hom (1 : M)) = (1 : k) at hv
  rw [h₀, map_zero] at hv
  exact zero_ne_one hv

private theorem target_not_projective : ¬ Projective M := by
  intro h
  letI : Projective M := h
  letI : Epi residue := residue_epi
  exact residue_nonsplit ⟨Projective.factorThru (𝟙 M) residue,
    Projective.factorThru_comp (𝟙 M) residue⟩

private theorem residue_not_flat : ¬ Module.Flat R k := by
  intro h
  letI : Module.Flat R k := h
  have hi : IsSMulRegular k (Polynomial.X : R) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero' Polynomial.X_ne_zero)
  have hsmul : (Polynomial.X : R) • (1 : k) = (Polynomial.X : R) • (0 : k) := by
    rw [X_torsion, smul_zero]
  exact one_ne_zero (hi hsmul)

private theorem evaluation_C : evaluation.comp (Polynomial.C : k →+* R) = RingHom.id k := by
  ext x
  exact Polynomial.eval_C

private def leftSquare : (𝟭 D) ⋙ L' ≅ L ⋙ F :=
  Functor.leftUnitor L' ≪≫
    eqToIso (congrArg ModuleCat.extendScalars evaluation_C.symm) ≪≫
      ModuleCat.extendScalarsComp (Polynomial.C : k →+* R) evaluation

/-- The four raw points are formed by the actual adjunction units before any comparison. -/
private def sourceUnit₀ : V₀ :=
  (a.unit.app (U.obj M)).hom (show U.obj M from (1 : M))

private def innerX : V₀ := (Polynomial.X : R) • sourceUnit₀

private def sourceX₁ : V₁ :=
  (a.unit.app (U.obj V₀)).hom (show U.obj V₀ from innerX)

private def rawUnit₀ : F.obj V₀ := (cEval.unit.app V₀).hom sourceUnit₀

private def rawX₁ : F.obj V₁ := (cEval.unit.app V₁).hom sourceX₁

private theorem sourceUnit₀_tensor :
    sourceUnit₀ = (1 : R) ⊗ₜ[k, Polynomial.C] (show U.obj M from (1 : M)) :=
  ModuleCat.extendRestrictScalarsAdj_unit_app_apply _ _ _

private theorem sourceX₁_tensor :
    sourceX₁ = (1 : R) ⊗ₜ[k, Polynomial.C] (show U.obj V₀ from innerX) :=
  ModuleCat.extendRestrictScalarsAdj_unit_app_apply _ _ _

private theorem rawX₁_tensor :
    rawX₁ = (1 : k) ⊗ₜ[R, evaluation] sourceX₁ :=
  ModuleCat.extendRestrictScalarsAdj_unit_app_apply _ _ _

private theorem counit_sourceUnit₀ : (a.counit.app M).hom sourceUnit₀ = (1 : M) := by
  rw [sourceUnit₀_tensor]
  exact ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul M (1 : M)

private theorem counit_innerX : (a.counit.app M).hom innerX = 0 := by
  rw [innerX, map_smul, counit_sourceUnit₀, X_torsion]

private theorem counit_sourceX₁ : (a.counit.app V₀).hom sourceX₁ = innerX := by
  rw [sourceX₁_tensor]
  exact ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul V₀ innerX

private theorem outerUnit_innerX : (cEval.unit.app V₀).hom innerX = 0 := by
  have h := (cEval.unit.app V₀).hom.map_smul (Polynomial.X : R) sourceUnit₀
  change (cEval.unit.app V₀).hom innerX =
    evaluation Polynomial.X • (cEval.unit.app V₀).hom sourceUnit₀ at h
  exact h.trans (by simp [evaluation])

private theorem source_face₁_X : (G.map (a.counit.app M)).hom sourceX₁ = 0 := by
  rw [sourceX₁_tensor]
  change (L.map (U.map (a.counit.app M))).hom
    ((1 : R) ⊗ₜ[k, Polynomial.C] (show U.obj V₀ from innerX)) = 0
  rw [ModuleCat.ExtendScalars.map_tmul]
  have h : (U.map (a.counit.app M)).hom (show U.obj V₀ from innerX) = 0 :=
    counit_innerX
  rw [h, TensorProduct.tmul_zero]

private theorem mapped_face₀_X : (F.map (a.counit.app V₀)).hom rawX₁ = 0 := by
  have h := ConcreteCategory.congr_hom
    (cEval.unit_naturality (a.counit.app V₀)) sourceX₁
  change (cEval.unit.app V₀).hom ((a.counit.app V₀).hom sourceX₁) =
    (F.map (a.counit.app V₀)).hom rawX₁ at h
  rw [counit_sourceX₁, outerUnit_innerX] at h
  exact h.symm

private theorem mapped_face₁_X : (F.map (G.map (a.counit.app M))).hom rawX₁ = 0 := by
  have h := ConcreteCategory.congr_hom
    (cEval.unit_naturality (G.map (a.counit.app M))) sourceX₁
  change (cEval.unit.app V₀).hom ((G.map (a.counit.app M)).hom sourceX₁) =
    (F.map (G.map (a.counit.app M))).hom rawX₁ at h
  rw [source_face₁_X, map_zero] at h
  exact h.symm

/-- The coefficient coordinate uses the actual restricted field action. -/
private def coefficientValue : U.obj M →ₗ[k] k where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' c m := by
    change evaluation (Polynomial.C c) * (m : k) = c * (m : k)
    rw [Polynomial.eval_C]

private def innerBilinear : U.obj Z →ₗ[k] U.obj M →ₗ[k] k where
  toFun p := p.coeff 1 • coefficientValue
  map_add' p q := by
    ext m
    change (p + q).coeff 1 * coefficientValue m =
      p.coeff 1 * coefficientValue m + q.coeff 1 * coefficientValue m
    rw [Polynomial.coeff_add, add_mul]
  map_smul' c p := by
    ext m
    change (Polynomial.C c * p).coeff 1 * coefficientValue m =
      c * (p.coeff 1 * coefficientValue m)
    rw [Polynomial.coeff_C_mul, mul_assoc]

/-- Differentiation at zero on the polynomial tensor factor. -/
private def innerDecoder : U.obj V₀ ⟶ ModuleCat.of k k := ModuleCat.ofHom {
  toFun := TensorProduct.lift innerBilinear
  map_add' := (TensorProduct.lift innerBilinear).map_add
  map_smul' := fun c x => by
    induction x using TensorProduct.inductionOn with
    | tmul p m =>
      change (TensorProduct.lift innerBilinear)
        ((Polynomial.C c * p) ⊗ₜ[k, Polynomial.C] m) =
          c * (TensorProduct.lift innerBilinear) (p ⊗ₜ[k, Polynomial.C] m)
      rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      change (Polynomial.C c * p).coeff 1 * coefficientValue m =
        c * (p.coeff 1 * coefficientValue m)
      rw [Polynomial.coeff_C_mul, mul_assoc]
    | add x y hx hy =>
      rw [smul_add, map_add, map_add, hx, hy, smul_add] }

private theorem innerDecoder_tmul (p : R) (m : U.obj M) :
    innerDecoder.hom (p ⊗ₜ[k, Polynomial.C] m) = p.coeff 1 * coefficientValue m :=
  TensorProduct.lift.tmul (f' := innerBilinear) p m

private theorem innerDecoder_X : innerDecoder.hom (show U.obj V₀ from innerX) = 1 := by
  rw [innerX, sourceUnit₀_tensor, ModuleCat.ExtendScalars.smul_tmul, mul_one]
  rw [innerDecoder_tmul]
  simp only [Polynomial.coeff_X_one, coefficientValue, LinearMap.coe_mk, mul_one]

private theorem evaluation_coeff_zero (p : R) : evaluation p = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.coeff_add]
  | monomial n c =>
    cases n <;> simp [evaluation, Polynomial.eval_monomial, Polynomial.coeff_monomial]

/-- This is the actual three-face degree-two bar relation detected by the derivative. -/
private theorem derivative_boundary (p q : R) (m : k) :
    evaluation p * q.coeff 1 * m - (p * q).coeff 1 * m +
      p.coeff 1 * evaluation q * m = 0 := by
  rw [evaluation_coeff_zero, evaluation_coeff_zero, Polynomial.mul_coeff_one, add_mul]
  abel

private def outerBilinear : U.obj Z →ₗ[k] U.obj V₀ →ₗ[k] k where
  toFun p := evaluation p • innerDecoder.hom
  map_add' p q := by
    ext m
    change evaluation (p + q) * innerDecoder.hom m =
      evaluation p * innerDecoder.hom m + evaluation q * innerDecoder.hom m
    rw [map_add, add_mul]
  map_smul' c p := by
    ext m
    change evaluation (Polynomial.C c * p) * innerDecoder.hom m =
      c * (evaluation p * innerDecoder.hom m)
    rw [map_mul, Polynomial.eval_C, mul_assoc]

/-- The functional is R-linear into the actual evaluation-restricted coefficient module. -/
private def outerFunctional :
    V₁ ⟶ (ModuleCat.restrictScalars evaluation).obj (ModuleCat.of k k) := ModuleCat.ofHom {
  toFun := TensorProduct.lift outerBilinear
  map_add' := (TensorProduct.lift outerBilinear).map_add
  map_smul' := fun p x => by
    induction x using TensorProduct.inductionOn with
    | tmul q m =>
      change (TensorProduct.lift outerBilinear)
        ((p * q) ⊗ₜ[k, Polynomial.C] m) =
          evaluation p * (TensorProduct.lift outerBilinear) (q ⊗ₜ[k, Polynomial.C] m)
      rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      change evaluation (p * q) * innerDecoder.hom m =
        evaluation p * (evaluation q * innerDecoder.hom m)
      rw [map_mul, mul_assoc]
    | add x y hx hy =>
      rw [smul_add, map_add, map_add, hx, hy, smul_add] }

private theorem outerFunctional_tmul (p : R) (m : U.obj V₀) :
    outerFunctional.hom (p ⊗ₜ[k, Polynomial.C] m) =
      evaluation p * innerDecoder.hom m := TensorProduct.lift.tmul (f' := outerBilinear) p m

/-- The detector on the original scalar-extension tensor is obtained by native adjunction. -/
private def rawDecoder : F.obj V₁ ⟶ ModuleCat.of k k :=
  (cEval.homEquiv V₁ (ModuleCat.of k k)).symm outerFunctional

private theorem rawDecoder_outerUnit (x : V₁) :
    rawDecoder.hom ((cEval.unit.app V₁).hom x) = outerFunctional.hom x := by
  have h := congrArg (fun f : V₁ ⟶
      (ModuleCat.restrictScalars evaluation).obj (ModuleCat.of k k) => f.hom x)
    ((cEval.homEquiv V₁ (ModuleCat.of k k)).apply_symm_apply outerFunctional)
  simpa only [rawDecoder, ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
    ModuleCat.extendRestrictScalarsAdj_unit_app_apply] using h

private theorem rawDecoder_X : rawDecoder.hom rawX₁ = 1 := by
  rw [rawX₁, rawDecoder_outerUnit, sourceX₁_tensor, outerFunctional_tmul]
  rw [map_one, one_mul, innerDecoder_X]

private theorem rawX₁_nonzero : rawX₁ ≠ 0 := by
  intro h
  have hd := rawDecoder_X
  rw [h, map_zero] at hd
  exact zero_ne_one hd

private theorem counit_tmul (N : C) (p : R) (m : U.obj N) :
    (a.counit.app N).hom (p ⊗ₜ[k, Polynomial.C] m) = p • (show N from m) := by
  have ht : (p ⊗ₜ[k, Polynomial.C] m : G.obj N) =
      p • ((1 : R) ⊗ₜ[k, Polynomial.C] m) := by
    rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
  rw [ht, map_smul]
  rw [ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul]

private theorem G_map_tmul {N N' : C} (f : N ⟶ N') (p : R) (m : U.obj N) :
    (G.map f).hom (p ⊗ₜ[k, Polynomial.C] m) =
      p ⊗ₜ[k, Polynomial.C] (show U.obj N' from f.hom (show N from m)) :=
  ModuleCat.ExtendScalars.map_tmul _ (U.map f) p m

private def tripleBoundary : V₂ ⟶ V₁ :=
  a.counit.app V₁ - G.map (a.counit.app V₀) + G.map (G.map (a.counit.app M))

private theorem tripleBoundary_functional : tripleBoundary ≫ outerFunctional = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul p x =>
    induction x using TensorProduct.inductionOn with
    | tmul q y =>
      induction y using TensorProduct.inductionOn with
      | tmul r m =>
        change outerFunctional.hom
          ((a.counit.app V₁).hom
              (p ⊗ₜ[k, Polynomial.C] (q ⊗ₜ[k, Polynomial.C] (r ⊗ₜ[k, Polynomial.C] m))) -
            (G.map (a.counit.app V₀)).hom
              (p ⊗ₜ[k, Polynomial.C] (q ⊗ₜ[k, Polynomial.C] (r ⊗ₜ[k, Polynomial.C] m))) +
            (G.map (G.map (a.counit.app M))).hom
              (p ⊗ₜ[k, Polynomial.C] (q ⊗ₜ[k, Polynomial.C] (r ⊗ₜ[k, Polynomial.C] m)))) = 0
        rw [map_add, map_sub, counit_tmul, ModuleCat.ExtendScalars.smul_tmul,
          G_map_tmul, counit_tmul, ModuleCat.ExtendScalars.smul_tmul,
          G_map_tmul, G_map_tmul, counit_tmul]
        rw [outerFunctional_tmul, outerFunctional_tmul, outerFunctional_tmul,
          innerDecoder_tmul, innerDecoder_tmul, innerDecoder_tmul]
        change evaluation (p * q) * (r.coeff 1 * coefficientValue m) -
            evaluation p * ((q * r).coeff 1 * coefficientValue m) +
            evaluation p * (q.coeff 1 * (evaluation r * coefficientValue m)) = 0
        rw [map_mul, Polynomial.mul_coeff_one, ← evaluation_coeff_zero q,
          ← evaluation_coeff_zero r]
        ring
      | add y z hy hz =>
        simp only [TensorProduct.tmul_add, map_add, hy, hz, zero_add]
    | add y z hy hz =>
      simp only [TensorProduct.tmul_add, map_add, hy, hz, zero_add]
  | add y z hy hz => rw [map_add, hy, hz, zero_add]

private theorem mapped_tripleBoundary_detector : F.map tripleBoundary ≫ rawDecoder = 0 := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  have hn := ConcreteCategory.congr_hom (cEval.unit_naturality tripleBoundary) x
  change (cEval.unit.app V₁).hom (tripleBoundary.hom x) =
    (F.map tripleBoundary).hom ((1 : k) ⊗ₜ[R, evaluation] x) at hn
  change rawDecoder.hom ((F.map tripleBoundary).hom ((1 : k) ⊗ₜ[R, evaluation] x)) = 0
  rw [← hn, rawDecoder_outerUnit]
  exact ConcreteCategory.congr_hom tripleBoundary_functional x

private abbrev sourceSimplicial : SimplicialObject D := P.left ⋙ F
private abbrev A : ChainComplex D ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex D).obj sourceSimplicial

private theorem bar_d₁ :
    A.d 1 0 = F.map (a.counit.app V₀) - F.map (G.map (a.counit.app M)) := by
  rw [AlternatingFaceMapComplex.obj_d_eq]
  have h₀ : sourceSimplicial.δ (0 : Fin 2) = F.map (a.counit.app V₀) := by
    rw [SimplicialObject.δ, Functor.comp_map]
    change F.map ((Comonad.resolutionAugmented G M).left.map _) = _
    rw [Comonad.resolutionAugmented_left, Comonad.resolutionBar_map_δ_op]
    rfl
  have h₁ : sourceSimplicial.δ (1 : Fin 2) = F.map (G.map (a.counit.app M)) := by
    rw [SimplicialObject.δ, Functor.comp_map]
    change F.map ((Comonad.resolutionAugmented G M).left.map _) = _
    rw [Comonad.resolutionAugmented_left, Comonad.resolutionBar_map_δ_op]
    rfl
  rw [Fin.sum_univ_two, h₀, h₁]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg]

private theorem bar_d₂ : A.d 2 1 = F.map tripleBoundary := by
  rw [AlternatingFaceMapComplex.obj_d_eq]
  have h₀ : sourceSimplicial.δ (0 : Fin 3) = F.map (a.counit.app V₁) := by
    rw [SimplicialObject.δ, Functor.comp_map]
    change F.map ((Comonad.resolutionAugmented G M).left.map _) = _
    rw [Comonad.resolutionAugmented_left, Comonad.resolutionBar_map_δ_op]
    rfl
  have h₁ : sourceSimplicial.δ (1 : Fin 3) = F.map (G.map (a.counit.app V₀)) := by
    rw [SimplicialObject.δ, Functor.comp_map]
    change F.map ((Comonad.resolutionAugmented G M).left.map _) = _
    rw [Comonad.resolutionAugmented_left, Comonad.resolutionBar_map_δ_op]
    rfl
  have h₂ : sourceSimplicial.δ (2 : Fin 3) = F.map (G.map (G.map (a.counit.app M))) := by
    rw [SimplicialObject.δ, Functor.comp_map]
    change F.map ((Comonad.resolutionAugmented G M).left.map _) = _
    rw [Comonad.resolutionAugmented_left, Comonad.resolutionBar_map_δ_op]
    rfl
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  simp only [tripleBoundary, F.map_add, F.map_sub]
  have hsign : (-1 : ℤ) ^ 2 = 1 := by decide
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, hsign,
    one_zsmul, neg_one_zsmul, sub_eq_add_neg]

private theorem rawX₁_cycle : (A.d 1 0).hom rawX₁ = 0 := by
  rw [bar_d₁]
  change (F.map (a.counit.app V₀)).hom rawX₁ -
    (F.map (G.map (a.counit.app M))).hom rawX₁ = 0
  rw [mapped_face₀_X, mapped_face₁_X, sub_self]

private theorem bar_boundary_decoder : A.d 2 1 ≫ rawDecoder = 0 := by
  rw [bar_d₂]
  exact mapped_tripleBoundary_detector

private def rawCyclePoint : ModuleCat.of k k ⟶ A.X 1 := ModuleCat.ofHom {
  toFun c := c • rawX₁
  map_add' c d := add_smul c d rawX₁
  map_smul' c d := mul_smul c d rawX₁ }

private theorem rawCyclePoint_d : rawCyclePoint ≫ A.d 1 0 = 0 := by
  ext c
  change (A.d 1 0).hom (c • rawX₁) = 0
  rw [map_smul, rawX₁_cycle, smul_zero]

private def classPoint : ModuleCat.of k k ⟶ A.homology 1 :=
  A.liftCycles rawCyclePoint 0 (by norm_num) rawCyclePoint_d ≫ A.homologyπ 1

private def classX : A.homology 1 := classPoint.hom (1 : k)

private def classTwoX : A.homology 1 := classPoint.hom (2 : k)

private theorem cycles_boundary_detector :
    (A.sc 1).toCycles ≫ (A.sc 1).iCycles ≫ rawDecoder = 0 := by
  rw [← Category.assoc, ShortComplex.toCycles_i]
  change A.d 2 1 ≫ rawDecoder = 0
  exact bar_boundary_decoder

private def homologyDecoder : A.homology 1 ⟶ ModuleCat.of k k :=
  (A.sc 1).descHomology ((A.sc 1).iCycles ≫ rawDecoder) cycles_boundary_detector

private theorem classPoint_decoder : classPoint ≫ homologyDecoder = rawCyclePoint ≫ rawDecoder := by
  change (A.liftCycles rawCyclePoint 0 (by norm_num) rawCyclePoint_d ≫
      (A.sc 1).homologyπ) ≫
    (A.sc 1).descHomology ((A.sc 1).iCycles ≫ rawDecoder) cycles_boundary_detector = _
  rw [Category.assoc, ShortComplex.π_descHomology, ← Category.assoc]
  change (A.liftCycles rawCyclePoint 0 (by norm_num) rawCyclePoint_d ≫ A.iCycles 1) ≫
    rawDecoder = rawCyclePoint ≫ rawDecoder
  rw [HomologicalComplex.liftCycles_i]

private theorem classX_value : homologyDecoder.hom classX = 1 := by
  have h := ConcreteCategory.congr_hom classPoint_decoder (1 : k)
  change homologyDecoder.hom classX = rawDecoder.hom ((1 : k) • rawX₁) at h
  exact h.trans (by rw [one_smul, rawDecoder_X])

private theorem classTwoX_value : homologyDecoder.hom classTwoX = 2 := by
  have h := ConcreteCategory.congr_hom classPoint_decoder (2 : k)
  change homologyDecoder.hom classTwoX = rawDecoder.hom ((2 : k) • rawX₁) at h
  exact h.trans (by rw [map_smul, rawDecoder_X, smul_eq_mul, mul_one])

private theorem classX_nonzero : classX ≠ 0 := by
  intro h
  have hd := classX_value
  rw [h, map_zero] at hd
  exact zero_ne_one hd

private def twiceM : M ⟶ M := 𝟙 M + 𝟙 M

private def twiceBar : sourceSimplicial ⟶ sourceSimplicial :=
  Functor.whiskerRight (Comonad.resolutionHom G twiceM).left F

private def twiceA : A ⟶ A := (alternatingFaceMapComplex D).map twiceBar

private theorem power_additive (n : ℕ) : (Comonad.comonadPow G n).Additive := by
  induction n with
  | zero => infer_instance
  | succ n ih =>
    letI : (Comonad.comonadPow G n).Additive := ih
    infer_instance

private theorem twiceA_f (n : ℕ) : twiceA.f n = 𝟙 (A.X n) + 𝟙 (A.X n) := by
  letI : (Comonad.comonadPow G (n + 1)).Additive := power_additive (n + 1)
  change F.map ((Comonad.resolutionHom G twiceM).left.app (op ⦋n⦌)) = _
  rw [Comonad.resolutionHom_left_app]
  simp only [twiceM, Functor.map_add, Functor.map_id]

private theorem twiceA_X : (twiceA.f 1).hom rawX₁ = (2 : k) • rawX₁ := by
  rw [twiceA_f]
  change rawX₁ + rawX₁ = (2 : k) • rawX₁
  exact (two_smul k rawX₁).symm

private theorem classPoint_twice :
    classPoint ≫ HomologicalComplex.homologyMap twiceA 1 =
      classPoint + classPoint := by
  unfold classPoint
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]
  have hp : rawCyclePoint ≫ twiceA.f 1 = rawCyclePoint + rawCyclePoint := by
    rw [twiceA_f, Preadditive.comp_add, Category.comp_id]
  rw [hp]
  change (A.sc 1).liftCycles (rawCyclePoint + rawCyclePoint) _ ≫ (A.sc 1).homologyπ =
    (A.sc 1).liftCycles rawCyclePoint _ ≫ (A.sc 1).homologyπ +
      (A.sc 1).liftCycles rawCyclePoint _ ≫ (A.sc 1).homologyπ
  rw [← ShortComplex.add_liftCycles, Preadditive.add_comp]

private theorem twice_classX_value :
    homologyDecoder.hom ((HomologicalComplex.homologyMap twiceA 1).hom classX) = 2 := by
  have h := ConcreteCategory.congr_hom classPoint_twice (1 : k)
  change (HomologicalComplex.homologyMap twiceA 1).hom classX = classX + classX at h
  rw [h, map_add, classX_value]
  rfl

private abbrev liftField := ModuleCat.uliftFunctor.{1, 0} k

private def liftedClassX : liftField.obj (A.homology 1) := ULift.up classX

private theorem lifted_twice_value :
    ((liftField.map homologyDecoder).hom
      ((liftField.map (HomologicalComplex.homologyMap twiceA 1)).hom liftedClassX)).down = 2 := by
  change homologyDecoder.hom ((HomologicalComplex.homologyMap twiceA 1).hom classX) = 2
  exact twice_classX_value

private def coefficientTargetValue :
    M ⟶ (ModuleCat.restrictScalars evaluation).obj (ModuleCat.of k k) :=
  ModuleCat.ofHom LinearMap.id

private def targetDecoder : F.obj M ⟶ ModuleCat.of k k :=
  (cEval.homEquiv M (ModuleCat.of k k)).symm coefficientTargetValue

private theorem targetDecoder_unit (x : M) :
    targetDecoder.hom ((cEval.unit.app M).hom x) = (show k from x) := by
  have h := congrArg (fun f : M ⟶
      (ModuleCat.restrictScalars evaluation).obj (ModuleCat.of k k) => f.hom x)
    ((cEval.homEquiv M (ModuleCat.of k k)).apply_symm_apply coefficientTargetValue)
  simpa only [targetDecoder, coefficientTargetValue, ModuleCat.hom_ofHom,
    LinearMap.id_apply, ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
    ModuleCat.extendRestrictScalarsAdj_unit_app_apply] using h

private def rawUnitDecoder : F.obj V₀ ⟶ ModuleCat.of k k :=
  F.map (a.counit.app M) ≫ targetDecoder

private theorem rawUnit_value : rawUnitDecoder.hom rawUnit₀ = 1 := by
  have hn := ConcreteCategory.congr_hom (cEval.unit_naturality (a.counit.app M)) sourceUnit₀
  change (cEval.unit.app M).hom ((a.counit.app M).hom sourceUnit₀) =
    (F.map (a.counit.app M)).hom rawUnit₀ at hn
  change targetDecoder.hom ((F.map (a.counit.app M)).hom rawUnit₀) = 1
  rw [← hn, counit_sourceUnit₀, targetDecoder_unit]

private abbrev N : ChainComplex D ℕ := (normalizedMooreComplex D).obj sourceSimplicial

private abbrev normalization : A ⟶ N :=
  DoldKan.PInftyToNormalizedMooreComplex sourceSimplicial

private abbrev inclusion : N ⟶ A := inclusionOfMooreComplexMap sourceSimplicial

private def normalizedClassX : N.homology 1 :=
  (HomologicalComplex.homologyMap normalization 1).hom classX

private def normalizedClassTwoX : N.homology 1 :=
  (HomologicalComplex.homologyMap normalization 1).hom classTwoX

private def normalizedDecoder : N.homology 1 ⟶ ModuleCat.of k k :=
  HomologicalComplex.homologyMap inclusion 1 ≫ homologyDecoder

private theorem normalization_detector :
    HomologicalComplex.homologyMap normalization 1 ≫ normalizedDecoder = homologyDecoder := by
  change HomologicalComplex.homologyMap normalization 1 ≫
      (HomologicalComplex.homologyMap inclusion 1 ≫ homologyDecoder) = homologyDecoder
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp]
  rw [DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap]
  rw [(DoldKan.homotopyPInftyToId sourceSimplicial).homologyMap_eq 1,
    HomologicalComplex.homologyMap_id, Category.id_comp]

private theorem normalizedClassX_value : normalizedDecoder.hom normalizedClassX = 1 := by
  have h := ConcreteCategory.congr_hom normalization_detector classX
  exact h.trans classX_value

private theorem normalizedClassTwoX_value : normalizedDecoder.hom normalizedClassTwoX = 2 := by
  have h := ConcreteCategory.congr_hom normalization_detector classTwoX
  exact h.trans classTwoX_value

private theorem normalizedClassX_nonzero : normalizedClassX ≠ 0 := by
  intro h
  have hd := normalizedClassX_value
  rw [h, map_zero] at hd
  exact zero_ne_one hd

private def twiceN : N ⟶ N := (normalizedMooreComplex D).map twiceBar

private theorem normalization_twice : twiceA ≫ normalization = normalization ≫ twiceN :=
  DoldKan.PInftyToNormalizedMooreComplex_naturality twiceBar

private theorem normalized_twice_value :
    normalizedDecoder.hom ((HomologicalComplex.homologyMap twiceN 1).hom normalizedClassX) = 2 := by
  have h := congrArg (fun f : A ⟶ N => HomologicalComplex.homologyMap f 1)
    normalization_twice
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
  have hp := ConcreteCategory.congr_hom h classX
  change (HomologicalComplex.homologyMap normalization 1).hom
      ((HomologicalComplex.homologyMap twiceA 1).hom classX) =
    (HomologicalComplex.homologyMap twiceN 1).hom normalizedClassX at hp
  rw [← hp]
  have hd := ConcreteCategory.congr_hom normalization_detector
    ((HomologicalComplex.homologyMap twiceA 1).hom classX)
  exact hd.trans twice_classX_value

private instance : U'.Full := Functor.Full.of_iso (ModuleCat.restrictScalarsId k).symm

private def scalarSquare : Comonad.FunctorSquare G H F :=
  Adjunction.ComonadSquare.functorSquare a b leftSquare

private theorem scalarSquare_component : scalarSquare.app M =
    leftSquare.inv.app (U.obj M) ≫
      L'.map ((Adjunction.ComonadSquare.rightMate a b leftSquare).app M) :=
  Adjunction.ComonadSquare.functorSquare_app a b leftSquare M

private def targetUnitDecoder : H.obj (F.obj M) ⟶ ModuleCat.of k k :=
  b.counit.app (F.obj M) ≫ targetDecoder

private theorem scalarSquare_unit_value :
    targetUnitDecoder.hom ((scalarSquare.app M).hom rawUnit₀) = 1 := by
  have h := ConcreteCategory.congr_hom (scalarSquare.counit M) rawUnit₀
  change (b.counit.app (F.obj M)).hom ((scalarSquare.app M).hom rawUnit₀) =
    (F.map (a.counit.app M)).hom rawUnit₀ at h
  change targetDecoder.hom ((b.counit.app (F.obj M)).hom
    ((scalarSquare.app M).hom rawUnit₀)) = 1
  rw [h]
  exact rawUnit_value

private theorem scalarSquare_X_zero : (scalarSquare.app V₀).hom rawX₁ = 0 := by
  have hi : Function.Injective (b.counit.app (F.obj V₀)).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hi
  rw [map_zero]
  have h := ConcreteCategory.congr_hom (scalarSquare.counit V₀) rawX₁
  change (b.counit.app (F.obj V₀)).hom ((scalarSquare.app V₀).hom rawX₁) =
    (F.map (a.counit.app V₀)).hom rawX₁ at h
  exact h.trans mapped_face₀_X

private theorem scalarSquare_not_injective : ¬ Function.Injective (scalarSquare.app V₀).hom := by
  intro h
  exact rawX₁_nonzero (h (scalarSquare_X_zero.trans (map_zero _).symm))

private theorem scalarSquare_two_unit_value :
    targetUnitDecoder.hom ((scalarSquare.app M).hom ((2 : k) • rawUnit₀)) = 2 := by
  rw [map_smul, map_smul, scalarSquare_unit_value, smul_eq_mul, mul_one]

private abbrev originalN : ChainComplex C ℕ := (normalizedMooreComplex C).obj P.left

private def originalNormalizedUnit : originalN.X 0 :=
  ((DoldKan.PInftyToNormalizedMooreComplex P.left).f 0).hom sourceUnit₀

/-- This incoming point is formed in the original Moore complex before scalar extension. -/
private def scalarNormalizedUnit : F.obj (originalN.X 0) :=
  (cEval.unit.app (originalN.X 0)).hom originalNormalizedUnit

private theorem originalNormalizedUnit_inclusion :
    ((inclusionOfMooreComplexMap P.left).f 0).hom originalNormalizedUnit = sourceUnit₀ := by
  have h := congrArg (fun f => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap P.left)
  rw [HomologicalComplex.comp_f, DoldKan.PInfty_f_0] at h
  exact ConcreteCategory.congr_hom h sourceUnit₀

private theorem scalarNormalizedUnit_inclusion :
    (F.map ((inclusionOfMooreComplexMap P.left).f 0)).hom scalarNormalizedUnit = rawUnit₀ := by
  have h := ConcreteCategory.congr_hom
    (cEval.unit_naturality ((inclusionOfMooreComplexMap P.left).f 0)) originalNormalizedUnit
  change (cEval.unit.app V₀).hom
      (((inclusionOfMooreComplexMap P.left).f 0).hom originalNormalizedUnit) =
    (F.map ((inclusionOfMooreComplexMap P.left).f 0)).hom scalarNormalizedUnit at h
  rw [originalNormalizedUnit_inclusion] at h
  exact h.symm

private abbrev liftedA : ChainComplex (ModuleCat.{1} k) ℕ :=
  (liftField.mapHomologicalComplex (ComplexShape.down ℕ)).obj A

private abbrev liftedCyclePoint := liftField.map rawCyclePoint

private theorem liftedCyclePoint_d : liftedCyclePoint ≫ liftedA.d 1 0 = 0 := by
  change liftField.map rawCyclePoint ≫ liftField.map (A.d 1 0) = 0
  rw [← liftField.map_comp, rawCyclePoint_d, liftField.map_zero]

private def liftedActualClassPoint : liftField.obj (ModuleCat.of k k) ⟶ liftedA.homology 1 :=
  liftedA.liftCycles liftedCyclePoint 0 (by norm_num) liftedCyclePoint_d ≫ liftedA.homologyπ 1

/-- This lifted class is obtained from its raw lifted cycle, before any homology comparison. -/
private def liftedActualClassX : liftedA.homology 1 :=
  liftedActualClassPoint.hom (ULift.up (1 : k))

private theorem liftedBoundary_decoder :
    (liftedA.sc 1).toCycles ≫ (liftedA.sc 1).iCycles ≫ liftField.map rawDecoder = 0 := by
  rw [← Category.assoc, ShortComplex.toCycles_i]
  change liftField.map (A.d 2 1) ≫ liftField.map rawDecoder = 0
  rw [← liftField.map_comp, bar_boundary_decoder, liftField.map_zero]

private def liftedActualDecoder : liftedA.homology 1 ⟶ liftField.obj (ModuleCat.of k k) :=
  (liftedA.sc 1).descHomology ((liftedA.sc 1).iCycles ≫ liftField.map rawDecoder)
    liftedBoundary_decoder

private theorem liftedActualClassPoint_decoder :
    liftedActualClassPoint ≫ liftedActualDecoder = liftedCyclePoint ≫ liftField.map rawDecoder := by
  change (liftedA.liftCycles liftedCyclePoint 0 (by norm_num) liftedCyclePoint_d ≫
      (liftedA.sc 1).homologyπ) ≫
    (liftedA.sc 1).descHomology ((liftedA.sc 1).iCycles ≫ liftField.map rawDecoder)
      liftedBoundary_decoder = _
  rw [Category.assoc, ShortComplex.π_descHomology, ← Category.assoc]
  change (liftedA.liftCycles liftedCyclePoint 0 (by norm_num) liftedCyclePoint_d ≫
    liftedA.iCycles 1) ≫ liftField.map rawDecoder = _
  rw [HomologicalComplex.liftCycles_i]

private theorem liftedActualClassX_value :
    (liftedActualDecoder.hom liftedActualClassX).down = 1 := by
  have h := ConcreteCategory.congr_hom liftedActualClassPoint_decoder (ULift.up (1 : k))
  have hd := congrArg ULift.down h
  change (liftedActualDecoder.hom liftedActualClassX).down =
    rawDecoder.hom ((1 : k) • rawX₁) at hd
  exact hd.trans (by rw [one_smul, rawDecoder_X])

private def liftedTwiceA : liftedA ⟶ liftedA :=
  (liftField.mapHomologicalComplex (ComplexShape.down ℕ)).map twiceA

private theorem liftedActualClassPoint_twice :
    liftedActualClassPoint ≫ HomologicalComplex.homologyMap liftedTwiceA 1 =
      liftedActualClassPoint + liftedActualClassPoint := by
  unfold liftedActualClassPoint
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]
  have hp : liftedCyclePoint ≫ liftedTwiceA.f 1 = liftedCyclePoint + liftedCyclePoint := by
    change liftField.map rawCyclePoint ≫ liftField.map (twiceA.f 1) = _
    rw [twiceA_f, liftField.map_add, liftField.map_id,
      Preadditive.comp_add, Category.comp_id]
  rw [hp]
  change (liftedA.sc 1).liftCycles (liftedCyclePoint + liftedCyclePoint) _ ≫
      (liftedA.sc 1).homologyπ =
    (liftedA.sc 1).liftCycles liftedCyclePoint _ ≫ (liftedA.sc 1).homologyπ +
      (liftedA.sc 1).liftCycles liftedCyclePoint _ ≫ (liftedA.sc 1).homologyπ
  rw [← ShortComplex.add_liftCycles, Preadditive.add_comp]

private theorem liftedActualTwice_value :
    (liftedActualDecoder.hom
      ((HomologicalComplex.homologyMap liftedTwiceA 1).hom liftedActualClassX)).down = 2 := by
  have h := ConcreteCategory.congr_hom liftedActualClassPoint_twice (ULift.up (1 : k))
  change (HomologicalComplex.homologyMap liftedTwiceA 1).hom liftedActualClassX =
    liftedActualClassX + liftedActualClassX at h
  rw [h, map_add]
  change (liftedActualDecoder.hom liftedActualClassX).down +
    (liftedActualDecoder.hom liftedActualClassX).down = 2
  rw [liftedActualClassX_value]
  rfl

private theorem bar_boundary_unitDecoder : A.d 1 0 ≫ rawUnitDecoder = 0 := by
  have hε : a.counit.app V₀ ≫ a.counit.app M =
      G.map (a.counit.app M) ≫ a.counit.app M :=
    (a.counit_naturality (a.counit.app M)).symm
  have h : F.map (a.counit.app V₀) ≫ F.map (a.counit.app M) =
      F.map (G.map (a.counit.app M)) ≫ F.map (a.counit.app M) := by
    rw [← F.map_comp, ← F.map_comp, hε]
  rw [bar_d₁, rawUnitDecoder, ← Category.assoc, Preadditive.sub_comp, h,
    sub_self, zero_comp]

private def rawUnitPoint : ModuleCat.of k k ⟶ A.X 0 := ModuleCat.ofHom {
  toFun c := c • rawUnit₀
  map_add' c d := add_smul c d rawUnit₀
  map_smul' c d := mul_smul c d rawUnit₀ }

private theorem rawUnitPoint_d : rawUnitPoint ≫ A.d 0 0 = 0 := by
  rw [A.shape 0 0 (by decide), comp_zero]

private def unitClassPoint : ModuleCat.of k k ⟶ A.homology 0 :=
  A.liftCycles rawUnitPoint 0 ChainComplex.next_nat_zero rawUnitPoint_d ≫ A.homologyπ 0

private def classUnit : A.homology 0 := unitClassPoint.hom (1 : k)

private theorem unitCycles_decoder :
    (A.sc 0).toCycles ≫ (A.sc 0).iCycles ≫ rawUnitDecoder = 0 := by
  rw [← Category.assoc, ShortComplex.toCycles_i]
  change A.d 1 0 ≫ rawUnitDecoder = 0
  exact bar_boundary_unitDecoder

private def unitHomologyDecoder : A.homology 0 ⟶ ModuleCat.of k k :=
  (A.sc 0).descHomology ((A.sc 0).iCycles ≫ rawUnitDecoder) unitCycles_decoder

private theorem unitClassPoint_decoder :
    unitClassPoint ≫ unitHomologyDecoder = rawUnitPoint ≫ rawUnitDecoder := by
  change (A.liftCycles rawUnitPoint 0 ChainComplex.next_nat_zero rawUnitPoint_d ≫
      (A.sc 0).homologyπ) ≫
    (A.sc 0).descHomology ((A.sc 0).iCycles ≫ rawUnitDecoder) unitCycles_decoder = _
  rw [Category.assoc, ShortComplex.π_descHomology, ← Category.assoc]
  change (A.liftCycles rawUnitPoint 0 ChainComplex.next_nat_zero rawUnitPoint_d ≫ A.iCycles 0) ≫
    rawUnitDecoder = _
  rw [HomologicalComplex.liftCycles_i]

private theorem classUnit_value : unitHomologyDecoder.hom classUnit = 1 := by
  have h := ConcreteCategory.congr_hom unitClassPoint_decoder (1 : k)
  change unitHomologyDecoder.hom classUnit = rawUnitDecoder.hom ((1 : k) • rawUnit₀) at h
  exact h.trans (by rw [one_smul, rawUnit_value])

private theorem classUnit_nonzero : classUnit ≠ 0 := by
  intro h
  have hd := classUnit_value
  rw [h, map_zero] at hd
  exact zero_ne_one hd

private def normalizedUnitClass : N.homology 0 :=
  (HomologicalComplex.homologyMap normalization 0).hom classUnit

private def normalizedUnitDecoder : N.homology 0 ⟶ ModuleCat.of k k :=
  HomologicalComplex.homologyMap inclusion 0 ≫ unitHomologyDecoder

private theorem normalizedUnitClass_value :
    normalizedUnitDecoder.hom normalizedUnitClass = 1 := by
  have h : HomologicalComplex.homologyMap normalization 0 ≫ normalizedUnitDecoder =
      unitHomologyDecoder := by
    change HomologicalComplex.homologyMap normalization 0 ≫
        (HomologicalComplex.homologyMap inclusion 0 ≫ unitHomologyDecoder) = unitHomologyDecoder
    rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp,
      DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap]
    rw [(DoldKan.homotopyPInftyToId sourceSimplicial).homologyMap_eq 0,
      HomologicalComplex.homologyMap_id, Category.id_comp]
  exact (ConcreteCategory.congr_hom h classUnit).trans classUnit_value

private abbrev targetP := Comonad.resolutionAugmented H (F.obj M)
private abbrev targetA : ChainComplex D ℕ := (alternatingFaceMapComplex D).obj targetP.left

private def barComparison : Comonad.BarFunctorSquare.source F G M ⟶ targetP :=
  Comonad.BarFunctorSquare.hom scalarSquare M

private def barA : A ⟶ targetA := (alternatingFaceMapComplex D).map barComparison.left

private theorem barA_zero : barA.f 0 = scalarSquare.app M :=
  Comonad.BarFunctorSquare.hom_left_zero scalarSquare M

private theorem barA_one : barA.f 1 = scalarSquare.app V₀ ≫ H.map (scalarSquare.app M) :=
  Comonad.BarFunctorSquare.hom_left_one scalarSquare M

private theorem barA_X_zero : (barA.f 1).hom rawX₁ = 0 := by
  rw [barA_one]
  change (H.map (scalarSquare.app M)).hom ((scalarSquare.app V₀).hom rawX₁) = 0
  rw [scalarSquare_X_zero, map_zero]

private theorem barA_unit_value : targetUnitDecoder.hom ((barA.f 0).hom rawUnit₀) = 1 := by
  rw [barA_zero]
  exact scalarSquare_unit_value

private theorem classPoint_bar_zero :
    classPoint ≫ HomologicalComplex.homologyMap barA 1 = 0 := by
  unfold classPoint
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]
  have hp : rawCyclePoint ≫ barA.f 1 = 0 := by
    ext c
    change (barA.f 1).hom (c • rawX₁) = 0
    rw [map_smul, barA_X_zero, smul_zero]
  rw [hp]
  have hc : targetA.liftCycles (0 : ModuleCat.of k k ⟶ targetA.X 1) 0 (by norm_num)
      (by simp) = 0 := by
    apply (cancel_mono (targetA.iCycles 1)).mp
    rw [HomologicalComplex.liftCycles_i, zero_comp]
  rw [hc, zero_comp]

private theorem bar_classX_zero : (HomologicalComplex.homologyMap barA 1).hom classX = 0 := by
  exact ConcreteCategory.congr_hom classPoint_bar_zero (1 : k)

private def targetTwiceA : targetA ⟶ targetA :=
  (alternatingFaceMapComplex D).map (Comonad.resolutionHom H (F.map twiceM)).left

private theorem bar_twice : twiceA ≫ barA = barA ≫ targetTwiceA := by
  have h := congrArg (fun f => f.left)
    (Comonad.BarFunctorSquare.hom_naturality scalarSquare twiceM)
  have h' := congrArg ((alternatingFaceMapComplex D).map) h
  simpa only [Functor.map_comp] using h'.symm

private theorem bar_left_twice_value :
    targetUnitDecoder.hom ((barA.f 0).hom ((twiceA.f 0).hom rawUnit₀)) = 2 := by
  rw [twiceA_f]
  change targetUnitDecoder.hom ((barA.f 0).hom (rawUnit₀ + rawUnit₀)) = 2
  rw [map_add, map_add, barA_unit_value]
  rfl

private theorem bar_right_twice_value :
    targetUnitDecoder.hom ((targetTwiceA.f 0).hom ((barA.f 0).hom rawUnit₀)) = 2 := by
  have h := congrArg (fun f => f.f 0) bar_twice
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
  have hp := ConcreteCategory.congr_hom h rawUnit₀
  change (barA.f 0).hom ((twiceA.f 0).hom rawUnit₀) =
    (targetTwiceA.f 0).hom ((barA.f 0).hom rawUnit₀) at hp
  rw [← hp]
  exact bar_left_twice_value

private theorem lifted_bar_twice_value :
    ((liftField.map targetUnitDecoder).hom
      ((liftField.map (barA.f 0)).hom
        ((liftField.map (twiceA.f 0)).hom (ULift.up rawUnit₀)))).down = 2 := by
  change targetUnitDecoder.hom ((barA.f 0).hom ((twiceA.f 0).hom rawUnit₀)) = 2
  exact bar_left_twice_value

example : (Polynomial.X : R) • (1 : M) = 0 ∧ (Polynomial.X : R) ≠ 0 :=
  ⟨X_torsion, Polynomial.X_ne_zero⟩

example : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := residue_nonsplit

example : ¬ Projective M := target_not_projective

example : ¬ Module.Flat R k := residue_not_flat

example : (F.map (a.counit.app V₀)).hom rawX₁ = 0 ∧
    (F.map (G.map (a.counit.app M))).hom rawX₁ = 0 :=
  ⟨mapped_face₀_X, mapped_face₁_X⟩

example : rawDecoder.hom rawX₁ = 1 ∧ rawX₁ ≠ 0 :=
  ⟨rawDecoder_X, rawX₁_nonzero⟩

example : homologyDecoder.hom classX = 1 ∧ classX ≠ 0 :=
  ⟨classX_value, classX_nonzero⟩

example : homologyDecoder.hom classTwoX = (2 : k) ∧ homologyDecoder.hom classTwoX ≠ 0 :=
  ⟨classTwoX_value, by rw [classTwoX_value]; decide⟩

example : rawUnitDecoder.hom rawUnit₀ = 1 := rawUnit_value

example : homologyDecoder.hom ((HomologicalComplex.homologyMap twiceA 1).hom classX) = 2 :=
  twice_classX_value

example : ((liftField.map homologyDecoder).hom
    ((liftField.map (HomologicalComplex.homologyMap twiceA 1)).hom liftedClassX)).down = 2 :=
  lifted_twice_value

example : normalizedDecoder.hom normalizedClassX = 1 ∧ normalizedClassX ≠ 0 :=
  ⟨normalizedClassX_value, normalizedClassX_nonzero⟩

example : normalizedDecoder.hom normalizedClassTwoX = 2 := normalizedClassTwoX_value

example : normalizedDecoder.hom
    ((HomologicalComplex.homologyMap twiceN 1).hom normalizedClassX) = 2 :=
  normalized_twice_value

example : targetUnitDecoder.hom ((scalarSquare.app M).hom rawUnit₀) = 1 :=
  scalarSquare_unit_value

example : (scalarSquare.app V₀).hom rawX₁ = 0 ∧ rawDecoder.hom rawX₁ = 1 :=
  ⟨scalarSquare_X_zero, rawDecoder_X⟩

example : ¬ Function.Injective (scalarSquare.app V₀).hom := scalarSquare_not_injective

example : targetUnitDecoder.hom ((scalarSquare.app M).hom ((2 : k) • rawUnit₀)) = 2 :=
  scalarSquare_two_unit_value

example : (liftedActualDecoder.hom liftedActualClassX).down = 1 :=
  liftedActualClassX_value

example : (liftedActualDecoder.hom
    ((HomologicalComplex.homologyMap liftedTwiceA 1).hom liftedActualClassX)).down = 2 :=
  liftedActualTwice_value

example : unitHomologyDecoder.hom classUnit = 1 ∧ classUnit ≠ 0 :=
  ⟨classUnit_value, classUnit_nonzero⟩

example : normalizedUnitDecoder.hom normalizedUnitClass = 1 := normalizedUnitClass_value

example : targetUnitDecoder.hom ((barA.f 0).hom rawUnit₀) = 1 := barA_unit_value

example : (HomologicalComplex.homologyMap barA 1).hom classX = 0 ∧ classX ≠ 0 :=
  ⟨bar_classX_zero, classX_nonzero⟩

example : targetUnitDecoder.hom ((barA.f 0).hom ((twiceA.f 0).hom rawUnit₀)) = 2 ∧
    targetUnitDecoder.hom ((targetTwiceA.f 0).hom ((barA.f 0).hom rawUnit₀)) = 2 :=
  ⟨bar_left_twice_value, bar_right_twice_value⟩

example : ((liftField.map targetUnitDecoder).hom
    ((liftField.map (barA.f 0)).hom
      ((liftField.map (twiceA.f 0)).hom (ULift.up rawUnit₀)))).down = 2 :=
  lifted_bar_twice_value

end NormalizedBarScalarSquareTests

end
