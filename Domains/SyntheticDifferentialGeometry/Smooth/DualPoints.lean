/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.SyntheticDifferentialGeometry.Smooth.FunctionAlgebra
public import MathlibExt.RingTheory.Derivation.Along
public import MathlibExt.Geometry.Manifold.PointDerivationEquivTangentSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Dual-number points and smooth families

Real-algebra maps `Functions Y →ₐ[ℝ] ℝ[ε]` are first jets `(x,v)` of the
finite real Euclidean carrier of `Y`. Reduction is evaluation at the coordinate
values of the reduced map, and the second coefficient is differentiation in the
vector recovered from the tangent coordinate values.

For Cartesian parameters `X`, the same classification gives an equivalence
`(Functions Y →ₐ[ℝ] (Functions X)[ε]) ≃ (X ⟶ Y) × (X ⟶ Y)`. The inverse
sends `(a,v)` to `f ↦ (f.comp a, x ↦ fderiv ℝ f (a x) (v x))`. Both families
are smooth because their coordinates are smooth; the first-jet inverse is smooth
by smoothness of Fréchet differentiation, and it is natural in smooth maps of the
parameter space. No continuity of the algebra maps, site, sheaf or nonreduced model
hypothesis is assumed.
-/

@[expose] public section
noncomputable section
open scoped ContDiff Manifold
open CategoryTheory

namespace SyntheticDifferentialGeometry.Smooth.CartesianSpace

/-- The real derivation along `evaluation x` with value `f ↦ fderiv ℝ f x v`.
The target action of `Functions Y` on `ℝ` is `f • r = f x * r`. -/
def pointDerivative {Y : CartesianSpace} (x v : Y.Carrier) :
    Derivation.Along (evaluation x) := by
  letI := (evaluation x).toRingHom.toModule
  let d := PointDerivation.ofTangentSpace 𝓘(ℝ, Y.Carrier) x v
  exact
    { toLinearMap := d.toLinearMap
      map_one_eq_zero' := d.map_one_eq_zero
      leibniz' f g := d.leibniz f g }

/-- The value of the native directional derivation at `x` in direction `v`
is `fderiv ℝ f x v`. -/
lemma pointDerivative_apply {Y : CartesianSpace} (x v : Y.Carrier) (f : Functions Y) :
    pointDerivative x v f = fderiv ℝ f x v := by
  change mfderiv 𝓘(ℝ, Y.Carrier) 𝓘(ℝ) f x v = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- The derivative of the `i`th coordinate function at `x` in direction `v` is `v i`. -/
lemma fderiv_coordinate {Y : CartesianSpace} (x v : Y.Carrier) (i : Fin Y.dimension) :
    fderiv ℝ (coordinate Y i) x v = v i := by
  change fderiv ℝ (fun y : Y.Carrier ↦ y i) x v = v i
  have h : HasFDerivAt (fun y : Y.Carrier ↦ y i)
      (PiLp.proj 2 (fun _ : Fin Y.dimension ↦ ℝ) i) x :=
    PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i
  rw [h.fderiv]
  rfl

/-- The first-jet real-algebra map `Functions Y →ₐ[ℝ] ℝ[ε]` at `x` in direction `v`,
with value `f ↦ (f x, fderiv ℝ f x v)`. -/
def jetEval {Y : CartesianSpace} (x v : Y.Carrier) : Functions Y →ₐ[ℝ] DualNumber ℝ :=
  DualNumber.liftDerivation (evaluation x) (pointDerivative x v)

/-- The value of the first-jet algebra map is `(f x, fderiv ℝ f x v)`. -/
lemma jetEval_apply {Y : CartesianSpace} (x v : Y.Carrier) (f : Functions Y) :
    jetEval x v f = (f x, fderiv ℝ f x v) := by
  apply TrivSqZeroExt.ext
  · rfl
  · exact pointDerivative_apply x v f

/-- The base and velocity encoded by coordinate values of a dual-number point:
`i ↦ (F (coordinate Y i)).fst` and `i ↦ (F (coordinate Y i)).snd`. -/
def pointCoordinates {Y : CartesianSpace} (F : Functions Y →ₐ[ℝ] DualNumber ℝ) :
    Y.Carrier × Y.Carrier :=
  (WithLp.toLp 2 fun i ↦ (F (coordinate Y i)).fst,
    WithLp.toLp 2 fun i ↦ (F (coordinate Y i)).snd)

/-- Every real-algebra map `F : Functions Y →ₐ[ℝ] ℝ[ε]` equals `jetEval x v` for
`(x, v) = pointCoordinates F`. No continuity of `F` is assumed. -/
lemma eq_jetEval {Y : CartesianSpace} (F : Functions Y →ₐ[ℝ] DualNumber ℝ) :
    F = jetEval (pointCoordinates F).1 (pointCoordinates F).2 := by
  let x := (pointCoordinates F).1
  have hbase (f : Functions Y) : (F f).fst = f x :=
    character_eq_evaluation (DualNumber.baseAlgHom F) f
  let := (DualNumber.baseAlgHom F).toRingHom.toModule
  let d : PointDerivation 𝓘(ℝ, Y.Carrier) x :=
    { toLinearMap := (DualNumber.tangentDerivation F).toLinearMap
      map_one_eq_zero' := by
        change (F 1).snd = 0
        rw [map_one]
        rfl
      leibniz' f g := by
        let f' : Functions Y := f
        let g' : Functions Y := g
        change (F (f' * g')).snd = f' x * (F g').snd + g' x * (F f').snd
        rw [map_mul, DualNumber.snd_mul, hbase, hbase, mul_comm (F f').snd] }
  obtain ⟨v, hv, -⟩ := PointDerivation.existsUnique_eq_fderiv d
  have hvel : v = (pointCoordinates F).2 := by
    ext i
    have hi := hv (coordinate Y i)
    change (F (coordinate Y i)).snd = fderiv ℝ (coordinate Y i) x v at hi
    rw [fderiv_coordinate] at hi
    exact hi.symm
  apply AlgHom.ext
  intro f
  rw [jetEval_apply]
  apply TrivSqZeroExt.ext
  · exact hbase f
  · exact (hv f).trans (congrArg (fderiv ℝ f x) hvel)

/-- Reading coordinates of `jetEval x v` returns the pair `(x,v)`. -/
@[simp]
lemma pointCoordinates_jetEval {Y : CartesianSpace} (x v : Y.Carrier) :
    pointCoordinates (jetEval x v) = (x, v) := by
  apply Prod.ext <;> ext i
  · change (jetEval x v (coordinate Y i)).fst = x i
    rw [jetEval_apply]
    rfl
  · change (jetEval x v (coordinate Y i)).snd = v i
    rw [jetEval_apply]
    exact fderiv_coordinate x v i

/-- Every real dual number `z` is a first jet on the line: the function
`t ↦ z.fst + z.snd * t 0` has value `z.fst` and derivative `z.snd` at `0`
in the direction of the unit vector `EuclideanSpace.single 0 1`. -/
lemma jetEval_line_affine (z : DualNumber ℝ) :
    jetEval 0 (EuclideanSpace.single 0 1)
      (algebraMap ℝ (Functions 1) z.fst + z.snd • coordinate 1 0) = z := by
  rw [map_add, AlgHom.commutes, map_smul, jetEval_apply, fderiv_coordinate]
  apply TrivSqZeroExt.ext
  · change z.fst + z.snd * (0 : (1 : CartesianSpace).Carrier) 0 = z.fst
    simp
  · change 0 + z.snd * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = z.snd
    simp

/-- Directional differentiation along smooth maps `a,v : X ⟶ Y`, bundled as
`x ↦ fderiv ℝ f (a x) (v x) : Functions X`. -/
def familyDirectionalDerivative {X Y : CartesianSpace} (f : Functions Y) (a v : X ⟶ Y) :
    Functions X :=
  ⟨fun x ↦ fderiv ℝ f (a x) (v x),
    ((f.contMDiff.contDiff.contDiff_fderiv_apply (by simp)).comp
      (a.contMDiff.contDiff.prodMk v.contMDiff.contDiff)).contMDiff⟩

private lemma familyDirectionalDerivative_apply {X Y : CartesianSpace} (f : Functions Y)
    (a v : X ⟶ Y) (x : X.Carrier) :
    familyDirectionalDerivative f a v x = (jetEval (a x) (v x) f).snd := by
  rw [jetEval_apply]
  rfl

/-- For smooth maps `a, v : X ⟶ Y`, the real-algebra map
`Functions Y →ₐ[ℝ] (Functions X)[ε]` with value
`f ↦ (f.comp a, x ↦ fderiv ℝ f (a x) (v x))`. Evaluating both output coefficients
at `x` gives `jetEval (a x) (v x) f`. -/
def familyJetEval {X Y : CartesianSpace} (a v : X ⟶ Y) :
    Functions Y →ₐ[ℝ] DualNumber (Functions X) where
  toFun f := (f.comp a, familyDirectionalDerivative f a v)
  map_one' := by
    apply TrivSqZeroExt.ext <;> apply ContMDiffMap.ext <;> intro x
    · rfl
    · change familyDirectionalDerivative 1 a v x = 0
      rw [familyDirectionalDerivative_apply, map_one]
      rfl
  map_zero' := by
    apply TrivSqZeroExt.ext <;> apply ContMDiffMap.ext <;> intro x
    · rfl
    · change familyDirectionalDerivative 0 a v x = 0
      rw [familyDirectionalDerivative_apply, map_zero]
      rfl
  map_add' f g := by
    apply TrivSqZeroExt.ext <;> apply ContMDiffMap.ext <;> intro x
    · rfl
    · change familyDirectionalDerivative (f + g) a v x =
        familyDirectionalDerivative f a v x + familyDirectionalDerivative g a v x
      rw [familyDirectionalDerivative_apply, familyDirectionalDerivative_apply,
        familyDirectionalDerivative_apply, map_add]
      rfl
  map_mul' f g := by
    apply TrivSqZeroExt.ext <;> apply ContMDiffMap.ext <;> intro x
    · rfl
    · change familyDirectionalDerivative (f * g) a v x =
        f (a x) * familyDirectionalDerivative g a v x +
          familyDirectionalDerivative f a v x * g (a x)
      rw [familyDirectionalDerivative_apply, familyDirectionalDerivative_apply,
        familyDirectionalDerivative_apply, map_mul, DualNumber.snd_mul, jetEval_apply,
        jetEval_apply]
      rfl
  commutes' r := by
    apply TrivSqZeroExt.ext <;> apply ContMDiffMap.ext <;> intro x
    · rfl
    · change familyDirectionalDerivative (algebraMap ℝ (Functions Y) r) a v x = 0
      rw [familyDirectionalDerivative_apply, AlgHom.commutes]
      rfl

/-- Precomposing the parameter space of a first-jet family by a smooth map
`h : T ⟶ X` composes both its base and velocity with `h`. The algebra map on
coefficients is literal precomposition of smooth functions. -/
lemma familyJetEval_precomp {T X Y : CartesianSpace} (h : T ⟶ X) (a v : X ⟶ Y) :
    (DualNumber.mapAlgHom (ContMDiffMap.compRightAlgHom ℝ ℝ h)).comp (familyJetEval a v) =
      familyJetEval (h ≫ a) (h ≫ v) := by
  apply AlgHom.ext
  intro f
  apply TrivSqZeroExt.ext
  · change (DualNumber.mapAlgHom (ContMDiffMap.compRightAlgHom ℝ ℝ h)
      (familyJetEval a v f)).fst = _
    rw [DualNumber.fst_mapAlgHom]
    apply ContMDiffMap.ext
    intro x
    rfl
  · change (DualNumber.mapAlgHom (ContMDiffMap.compRightAlgHom ℝ ℝ h)
      (familyJetEval a v f)).snd = _
    rw [DualNumber.snd_mapAlgHom]
    apply ContMDiffMap.ext
    intro x
    rfl

/-- For `F : Functions Y →ₐ[ℝ] (Functions X)[ε]`, the pair of smooth maps `X ⟶ Y`
with coordinate functions `i ↦ (F (coordinate Y i)).fst` and
`i ↦ (F (coordinate Y i)).snd`. -/
def familyCoordinates {X Y : CartesianSpace}
    (F : Functions Y →ₐ[ℝ] DualNumber (Functions X)) : (X ⟶ Y) × (X ⟶ Y) :=
  (mapOfAlgHom (DualNumber.baseAlgHom F), mapOfCoordinates X Y fun i ↦ (F (coordinate Y i)).snd)

/-- For `F : Functions Y →ₐ[ℝ] (Functions X)[ε]` and `x : X.Carrier`, evaluating both
coefficients of `F` at `x` gives `jetEval (a x) (v x)`, where
`(a, v) = familyCoordinates F`. -/
lemma family_at_eq_jetEval {X Y : CartesianSpace}
    (F : Functions Y →ₐ[ℝ] DualNumber (Functions X)) (x : X.Carrier) :
    (DualNumber.mapAlgHom (evaluation x)).comp F =
      jetEval ((familyCoordinates F).1 x) ((familyCoordinates F).2 x) := by
  have h : pointCoordinates ((DualNumber.mapAlgHom (evaluation x)).comp F) =
      ((familyCoordinates F).1 x, (familyCoordinates F).2 x) := by
    apply Prod.ext <;> ext i
    · change (DualNumber.mapAlgHom (evaluation x) (F (coordinate Y i))).fst = _
      rw [DualNumber.fst_mapAlgHom]
      rfl
    · change (DualNumber.mapAlgHom (evaluation x) (F (coordinate Y i))).snd = _
      rw [DualNumber.snd_mapAlgHom]
      rfl
  have hF := eq_jetEval ((DualNumber.mapAlgHom (evaluation x)).comp F)
  rw [h] at hF
  exact hF

/-- Every `F : Functions Y →ₐ[ℝ] (Functions X)[ε]` equals `familyJetEval a v` for
`(a, v) = familyCoordinates F`. -/
lemma family_eq_jetEval {X Y : CartesianSpace}
    (F : Functions Y →ₐ[ℝ] DualNumber (Functions X)) :
    F = familyJetEval (familyCoordinates F).1 (familyCoordinates F).2 := by
  apply AlgHom.ext
  intro f
  have h (x : X.Carrier) := DFunLike.congr_fun (family_at_eq_jetEval F x) f
  apply TrivSqZeroExt.ext <;> apply ContMDiffMap.ext <;> intro x
  · have hx := congrArg TrivSqZeroExt.fst (h x)
    change (DualNumber.mapAlgHom (evaluation x) (F f)).fst = _ at hx
    rw [DualNumber.fst_mapAlgHom, jetEval_apply] at hx
    exact hx
  · have hx := congrArg TrivSqZeroExt.snd (h x)
    change (DualNumber.mapAlgHom (evaluation x) (F f)).snd = _ at hx
    rw [DualNumber.snd_mapAlgHom, jetEval_apply] at hx
    exact hx

/-- Reading the base and velocity coordinates of a first-jet family returns
its original pair of smooth maps. -/
@[simp]
lemma familyCoordinates_jetEval {X Y : CartesianSpace} (a v : X ⟶ Y) :
    familyCoordinates (familyJetEval a v) = (a, v) := by
  apply Prod.ext <;> apply ContMDiffMap.ext <;> intro x <;> ext i
  · rfl
  · exact fderiv_coordinate (a x) (v x) i

/-- The equivalence `(Functions Y →ₐ[ℝ] (Functions X)[ε]) ≃ (X ⟶ Y) × (X ⟶ Y)`
sending `F` to `familyCoordinates F`, with inverse `(a, v) ↦ familyJetEval a v`. -/
def familyEquiv (X Y : CartesianSpace) :
    (Functions Y →ₐ[ℝ] DualNumber (Functions X)) ≃ (X ⟶ Y) × (X ⟶ Y) where
  toFun := familyCoordinates
  invFun p := familyJetEval p.1 p.2
  left_inv F := (family_eq_jetEval F).symm
  right_inv p := familyCoordinates_jetEval p.1 p.2

end SyntheticDifferentialGeometry.Smooth.CartesianSpace
