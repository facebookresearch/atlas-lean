/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Smooth.KockLawvereCriterion

/-!
# Consumers of real smooth characters, dual points and coordinate criteria

The examples evaluate actual coordinate maps and inverses on Euclidean carriers.
They use a nonlinear smooth function, two tangent components, a nonconstant
smooth parameter family, a dimension-zero empty-coordinate case, and the real and
smooth producers of both coordinate bijections.
-/

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold TensorProduct
open SyntheticDifferentialGeometry.Smooth
open SyntheticDifferentialGeometry.Smooth.CartesianSpace

namespace MathlibExtTest.Geometry.SyntheticDifferentialGeometry.Smooth.SmoothCharacterTests

/-! ## Fixtures -/

/-- The point `(1, 2)` of the plane. -/
private def p : (2 : CartesianSpace).Carrier := WithLp.toLp 2 ![1, 2]

/-- The tangent vector `(3, 5)` of the plane. -/
private def w : (2 : CartesianSpace).Carrier := WithLp.toLp 2 ![3, 5]

/-- The nonlinear function `x ↦ x₀ * x₁` on the plane. -/
private def product : Functions 2 := coordinate 2 0 * coordinate 2 1

private lemma product_apply (x : (2 : CartesianSpace).Carrier) : product x = x 0 * x 1 := rfl

/-! ## Real characters -/

-- Every character of the plane is evaluation at its coordinate values.
example (χ : Functions 2 →ₐ[ℝ] ℝ) (g : Functions 2) :
    χ g = g (pointOfCharacter χ) :=
  character_eq_evaluation χ g

-- The point of an evaluation character is the original point, coordinate by coordinate.
example : pointOfCharacter (evaluation p) = p := by
  ext i
  change evaluation p (coordinate 2 i) = p i
  rw [evaluation_apply, coordinate_apply]

-- A character's value on a nonlinear function is determined by its point.
example (χ : Functions 2 →ₐ[ℝ] ℝ) :
    χ product = (pointOfCharacter χ) 0 * (pointOfCharacter χ) 1 := by
  rw [character_eq_evaluation χ product, product_apply]

-- Reconstruction of precomposition gives the original smooth map, on its actual coordinates.
example (f : (1 : CartesianSpace) ⟶ 2) (x : (1 : CartesianSpace).Carrier) (i : Fin 2) :
    mapOfAlgHom (ContMDiffMap.compRightAlgHom ℝ ℝ f) x i = f x i := by
  rw [mapOfAlgHom_precomp]

example (φ : Functions 2 →ₐ[ℝ] Functions 1) :
    ContMDiffMap.compRightAlgHom ℝ ℝ (mapOfAlgHom φ) = φ :=
  precomp_mapOfAlgHom φ

-- The functor to opposite commutative algebras is fully faithful on actual objects.
example (X Y : CartesianSpace) (f : toCommAlgCatOp.obj X ⟶ toCommAlgCatOp.obj Y) :
    toCommAlgCatOp.map (toCommAlgCatOpFullyFaithful.preimage f) = f :=
  toCommAlgCatOpFullyFaithful.map_preimage f

example (X Y : CartesianSpace) (f : X ⟶ Y) :
    toCommAlgCatOpFullyFaithful.preimage (toCommAlgCatOp.map f) = f :=
  toCommAlgCatOpFullyFaithful.preimage_map f

example : toCommAlgCatOp.Full := inferInstance

example : toCommAlgCatOp.Faithful := inferInstance

-- Zero-dimensional functions are the scalars, also after tensoring with dual numbers.
example (f : Functions 0) : functionsZeroAlgEquiv f = f 0 := rfl

example (r : ℝ) : functionsZeroAlgEquiv.symm r = ContMDiffMap.const r :=
  functionsZeroAlgEquiv.symm_apply_eq.mpr rfl

example (f : Functions 0) (z : DualNumber ℝ) :
    functionsZeroTensorAlgEquiv (DualNumber ℝ) (f ⊗ₜ[ℝ] z) = f 0 • z :=
  functionsZeroTensorAlgEquiv_tmul _ f z

example (z : DualNumber ℝ) :
    (functionsZeroTensorAlgEquiv (DualNumber ℝ)).symm z = 1 ⊗ₜ[ℝ] z := by
  rw [AlgEquiv.symm_apply_eq, functionsZeroTensorAlgEquiv_tmul]
  change z = (1 : ℝ) • z
  exact (one_smul ℝ z).symm

/-! ## Dual-number points -/

-- The first jet at `p` in direction `w` on the nonlinear product: `(2, 1 * 5 + 3 * 2)`.
-- The tangent coefficient comes from the Leibniz law of the dual-number map.
example : jetEval p w product = ((2, 11) : DualNumber ℝ) := by
  have h : jetEval p w product =
      jetEval p w (coordinate 2 0) * jetEval p w (coordinate 2 1) :=
    map_mul (jetEval p w) (coordinate 2 0) (coordinate 2 1)
  rw [h, jetEval_apply, jetEval_apply, fderiv_coordinate, fderiv_coordinate]
  apply TrivSqZeroExt.ext
  · change p 0 * p 1 = 2
    simp [p]
  · change p 0 * w 1 + w 0 * p 1 = 11
    simp [p, w]
    norm_num

-- The point derivative sends the second coordinate to the second velocity component.
example : pointDerivative p w (coordinate 2 1) = 5 := by
  rw [pointDerivative_apply, fderiv_coordinate]
  rfl

-- Its Leibniz law on `x₀ * x₁` gives the tangent value `11`.
example : pointDerivative p w product = 11 := by
  rw [show product = coordinate 2 0 * coordinate 2 1 from rfl, Derivation.Along.leibniz,
    pointDerivative_apply, pointDerivative_apply, fderiv_coordinate, fderiv_coordinate,
    evaluation_apply, evaluation_apply]
  change p 0 * w 1 + w 0 * p 1 = 11
  simp [p, w]
  norm_num

-- Every dual point is the jet of its coordinates, and the coordinates read back.
example (F : Functions 2 →ₐ[ℝ] DualNumber ℝ) :
    F = jetEval (pointCoordinates F).1 (pointCoordinates F).2 :=
  eq_jetEval F

example : pointCoordinates (jetEval p w) = (p, w) := pointCoordinates_jetEval p w

-- Two tangent components are recovered separately from the coordinate functions.
example : (jetEval p w (coordinate 2 0)).snd = 3 ∧ (jetEval p w (coordinate 2 1)).snd = 5 := by
  rw [jetEval_apply, jetEval_apply, fderiv_coordinate, fderiv_coordinate]
  exact ⟨rfl, rfl⟩

/-! ## Smooth families -/

/-- The line coordinate `t ↦ t 0` on the one-dimensional Cartesian space. -/
private def t₀ : Functions 1 := coordinate 1 0

/-- The nonconstant smooth base family `t ↦ (t, t ^ 2)`. -/
private def curve : (1 : CartesianSpace) ⟶ 2 :=
  mapOfCoordinates 1 2 ![t₀, t₀ ^ 2]

/-- The nonconstant smooth velocity family `t ↦ (1, 2 t)`. -/
private def curveVelocity : (1 : CartesianSpace) ⟶ 2 :=
  mapOfCoordinates 1 2 ![1, 2 • t₀]

-- The family equivalence inverts the first-jet family, on both maps.
example : familyEquiv 1 2 (familyJetEval curve curveVelocity) = (curve, curveVelocity) :=
  familyCoordinates_jetEval curve curveVelocity

example (F : Functions 2 →ₐ[ℝ] DualNumber (Functions 1)) :
    familyJetEval (familyEquiv 1 2 F).1 (familyEquiv 1 2 F).2 = F :=
  (familyEquiv 1 2).symm_apply_apply F

example (F : Functions 2 →ₐ[ℝ] DualNumber (Functions 1)) :
    F = familyJetEval (familyCoordinates F).1 (familyCoordinates F).2 :=
  family_eq_jetEval F

-- The base of the family at parameter `t` is the moving point, read at a coordinate.
example (t : (1 : CartesianSpace).Carrier) :
    ((familyJetEval curve curveVelocity (coordinate 2 1)).fst) t = t 0 ^ 2 := rfl

-- The tangent coefficient of the family is directional differentiation along it.
example (f : Functions 2) :
    (familyJetEval curve curveVelocity f).snd =
      familyDirectionalDerivative f curve curveVelocity := rfl

-- At `t`, for the second coordinate, it is the velocity `2 t`.
example (t : (1 : CartesianSpace).Carrier) :
    familyDirectionalDerivative (coordinate 2 1) curve curveVelocity t = 2 * t 0 := by
  change fderiv ℝ (coordinate 2 1) (curve t) (curveVelocity t) = _
  rw [fderiv_coordinate]
  change (2 • t₀) t = _
  simp [t₀, two_mul]

-- A nonlinear function sees both moving tangent components, not just one coordinate.
example (t : (1 : CartesianSpace).Carrier) :
    (familyJetEval curve curveVelocity product).fst t = t 0 ^ 3 ∧
      (familyJetEval curve curveVelocity product).snd t = 3 * t 0 ^ 2 := by
  have hm : familyJetEval curve curveVelocity product =
      familyJetEval curve curveVelocity (coordinate 2 0) *
        familyJetEval curve curveVelocity (coordinate 2 1) :=
    map_mul (familyJetEval curve curveVelocity) (coordinate 2 0) (coordinate 2 1)
  rw [hm]
  constructor
  · change t 0 * t 0 ^ 2 = t 0 ^ 3
    ring
  · change curve t 0 * fderiv ℝ (coordinate 2 1) (curve t) (curveVelocity t) +
        fderiv ℝ (coordinate 2 0) (curve t) (curveVelocity t) * curve t 1 = _
    rw [fderiv_coordinate, fderiv_coordinate]
    have h0 : curve t 0 = t 0 := rfl
    have h1 : curve t 1 = t 0 ^ 2 := rfl
    have v0 : curveVelocity t 0 = 1 := rfl
    have v1 : curveVelocity t 1 = 2 * t 0 := by
      change (2 • t₀) t = _
      simp [t₀, two_mul]
    rw [h0, h1, v0, v1]
    ring

-- The coordinate assembly exposes its literal coordinate formula.
example (t : (1 : CartesianSpace).Carrier) : curve t 1 = t 0 ^ 2 :=
  mapOfCoordinates_apply 1 2 ![t₀, t₀ ^ 2] t 1

-- Reparametrizing the parameter space composes base and velocity.
example (h : (1 : CartesianSpace) ⟶ 1) :
    (DualNumber.mapAlgHom (ContMDiffMap.compRightAlgHom ℝ ℝ h)).comp
        (familyJetEval curve curveVelocity) =
      familyJetEval (h ≫ curve) (h ≫ curveVelocity) :=
  familyJetEval_precomp h curve curveVelocity

-- Evaluating a family at a parameter gives the pointwise first jet.
example (F : Functions 2 →ₐ[ℝ] DualNumber (Functions 1)) (t : (1 : CartesianSpace).Carrier) :
    (DualNumber.mapAlgHom (evaluation t)).comp F =
      jetEval ((familyCoordinates F).1 t) ((familyCoordinates F).2 t) :=
  family_at_eq_jetEval F t

/-! ## Coordinate criteria and their producers -/

-- Both coordinate bijections for the reals and for smooth functions are produced.
example : HasFunctionalCalculus ℝ ∧ HasBijectiveDerivationCoordinates ℝ :=
  ⟨real_hasFunctionalCalculus, real_hasBijectiveDerivationCoordinates⟩

example (X : CartesianSpace) :
    HasFunctionalCalculus (Functions X) ∧ HasBijectiveDerivationCoordinates (Functions X) :=
  ⟨functions_hasFunctionalCalculus X, functions_hasBijectiveDerivationCoordinates X⟩

-- Square-zero closure, and its converse using only functional calculus on the base.
example : HasFunctionalCalculus (DualNumber ℝ) ∧ HasBijectiveDerivationCoordinates (DualNumber ℝ) :=
  ⟨dualNumber_hasFunctionalCalculus real_hasFunctionalCalculus
      real_hasBijectiveDerivationCoordinates,
    dualNumber_hasBijectiveDerivationCoordinates real_hasFunctionalCalculus
      real_hasBijectiveDerivationCoordinates⟩

example (h : HasFunctionalCalculus (DualNumber (Functions 1))) :
    HasBijectiveDerivationCoordinates (Functions 1) :=
  (dualNumber_functionalCalculus_iff (functions_hasFunctionalCalculus 1)).mp h

-- Existence of coordinate derivations from functional calculus alone.
example (φ : Functions 2 →ₐ[ℝ] ℝ) :
    Function.Surjective (Derivation.Along.coordinates (coordinate 2) φ) :=
  derivationCoordinates_surjective_of_functionalCalculus real_hasFunctionalCalculus 2 φ

-- The real classification: first map is reduction, second sends coordinates to tangents.
example (F : Functions 2 →ₐ[ℝ] DualNumber ℝ) :
    (realKockLawvereEquiv 2 F).1 = DualNumber.baseAlgHom F := rfl

example : (realKockLawvereEquiv 2 (jetEval p w)).2 (coordinate 2 1) = 5 := by
  rw [realKockLawvereEquiv, DualNumber.coordinatePairEquiv_snd_apply, jetEval_apply,
    fderiv_coordinate]
  rfl

example (φ ψ : Functions 2 →ₐ[ℝ] ℝ) :
    (realKockLawvereEquiv 2).symm (φ, ψ) (coordinate 2 0) =
      (φ (coordinate 2 0), ψ (coordinate 2 0)) :=
  DualNumber.coordinatePairEquiv_symm_apply _ _ φ ψ 0

-- The smooth classification on the first-jet family, with its second map.
example (t : (1 : CartesianSpace).Carrier) :
    (smoothKockLawvereEquiv 1 2 (familyJetEval curve curveVelocity)).2 (coordinate 2 0) t = 1 := by
  rw [smoothKockLawvereEquiv, DualNumber.coordinatePairEquiv_snd_apply]
  exact fderiv_coordinate (curve t) (curveVelocity t) 0

example (φ ψ : Functions 2 →ₐ[ℝ] Functions 1) :
    (smoothKockLawvereEquiv 1 2).symm (φ, ψ) (coordinate 2 1) =
      (φ (coordinate 2 1), ψ (coordinate 2 1)) :=
  DualNumber.coordinatePairEquiv_symm_apply _ _ φ ψ 1

-- The second dual stage over the real line.
example (F : Functions 1 →ₐ[ℝ] DualNumber (DualNumber ℝ)) :
    (dualNumberKockLawvereEquiv 1 F).1 = DualNumber.baseAlgHom F := rfl

-- The general classifier applies directly at any fixed Cartesian source `Y`.
example (Y : CartesianSpace) (F : Functions Y →ₐ[ℝ] DualNumber ℝ) :
    (DualNumber.coordinatePairEquiv (coordinate Y) (real_hasFunctionalCalculus Y)
      (real_hasBijectiveDerivationCoordinates Y) F).1 = DualNumber.baseAlgHom F := rfl

example (Y : CartesianSpace) (φ ψ : Functions Y →ₐ[ℝ] ℝ) (i : Fin Y.dimension) :
    (DualNumber.coordinatePairEquiv (coordinate Y) (real_hasFunctionalCalculus Y)
      (real_hasBijectiveDerivationCoordinates Y)).symm (φ, ψ) (coordinate Y i) =
      (φ (coordinate Y i), ψ (coordinate Y i)) :=
  DualNumber.coordinatePairEquiv_symm_apply _ _ φ ψ i

-- A nonzero nested inverse: both coefficient maps are genuine, nonidentity first jets.
private def nestedPoint : Functions 2 →ₐ[ℝ] DualNumber (DualNumber ℝ) :=
  (dualNumberKockLawvereEquiv 2).symm (jetEval p w, jetEval w p)

private lemma nestedPoint_coordinate (i : Fin 2) :
    nestedPoint (coordinate 2 i) =
      (((p i, w i) : DualNumber ℝ), ((w i, p i) : DualNumber ℝ)) := by
  unfold nestedPoint dualNumberKockLawvereEquiv
  rw [DualNumber.coordinatePairEquiv_symm_apply, jetEval_apply, jetEval_apply,
    fderiv_coordinate, fderiv_coordinate]
  rfl

example : (nestedPoint (coordinate 2 0)).fst = ((1, 3) : DualNumber ℝ) ∧
    (nestedPoint (coordinate 2 0)).snd = ((3, 1) : DualNumber ℝ) := by
  rw [nestedPoint_coordinate]
  exact ⟨rfl, rfl⟩

private lemma nestedPoint_fst_fst (i : Fin 2) :
    (nestedPoint (coordinate 2 i)).fst.fst = p i := by
  rw [nestedPoint_coordinate]
  rfl

private lemma nestedPoint_fst_snd (i : Fin 2) :
    (nestedPoint (coordinate 2 i)).fst.snd = w i := by
  rw [nestedPoint_coordinate]
  rfl

private lemma nestedPoint_snd_fst (i : Fin 2) :
    (nestedPoint (coordinate 2 i)).snd.fst = w i := by
  rw [nestedPoint_coordinate]
  rfl

private lemma nestedPoint_snd_snd (i : Fin 2) :
    (nestedPoint (coordinate 2 i)).snd.snd = p i := by
  rw [nestedPoint_coordinate]
  rfl

-- On the nonlinear product, the `ε₁ε₂` coefficient `34` mixes both coefficient maps.
example : nestedPoint product =
    (((2, 11) : DualNumber ℝ), ((11, 34) : DualNumber ℝ)) := by
  have hm : nestedPoint product =
      nestedPoint (coordinate 2 0) * nestedPoint (coordinate 2 1) :=
    map_mul nestedPoint (coordinate 2 0) (coordinate 2 1)
  rw [hm]
  refine TrivSqZeroExt.ext (TrivSqZeroExt.ext ?_ ?_) (TrivSqZeroExt.ext ?_ ?_)
  · change (nestedPoint (coordinate 2 0) * nestedPoint (coordinate 2 1)).fst.fst = 2
    simp only [TrivSqZeroExt.fst_mul, nestedPoint_fst_fst]
    norm_num [p]
  · change (nestedPoint (coordinate 2 0) * nestedPoint (coordinate 2 1)).fst.snd = 11
    simp only [TrivSqZeroExt.fst_mul, DualNumber.snd_mul, nestedPoint_fst_fst,
      nestedPoint_fst_snd]
    norm_num [p, w]
  · change (nestedPoint (coordinate 2 0) * nestedPoint (coordinate 2 1)).snd.fst = 11
    simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
      nestedPoint_fst_fst, nestedPoint_snd_fst]
    norm_num [p, w]
  · change (nestedPoint (coordinate 2 0) * nestedPoint (coordinate 2 1)).snd.snd = 34
    simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_add, nestedPoint_fst_fst,
      nestedPoint_fst_snd, nestedPoint_snd_fst, nestedPoint_snd_snd]
    norm_num [p, w]

-- Both real properties also follow from dimension zero, along `Functions 0 ≃ₐ[ℝ] ℝ`.
example : HasFunctionalCalculus ℝ :=
  HasFunctionalCalculus.of_algEquiv functionsZeroAlgEquiv (functions_hasFunctionalCalculus 0)

example : HasBijectiveDerivationCoordinates ℝ :=
  HasBijectiveDerivationCoordinates.of_algEquiv functionsZeroAlgEquiv
    (functions_hasBijectiveDerivationCoordinates 0)

-- Every dual number is the jet of an actual affine line function.
example (z : DualNumber ℝ) :
    jetEval 0 (EuclideanSpace.single 0 1)
      (algebraMap ℝ (Functions 1) z.fst + z.snd • coordinate 1 0) = z :=
  jetEval_line_affine z

-- In dimension zero the coordinate tuple is empty, and every dual point is a constant.
example (F : Functions 0 →ₐ[ℝ] DualNumber ℝ) (f : Functions 0) :
    F f = (f 0, 0) := by
  rw [eq_jetEval F, jetEval_apply]
  congr 1
  · rw [Subsingleton.elim (pointCoordinates F).1 0]
  · rw [Subsingleton.elim (pointCoordinates F).2 0, map_zero]

end MathlibExtTest.Geometry.SyntheticDifferentialGeometry.Smooth.SmoothCharacterTests
