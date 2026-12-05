/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import MathlibExt.CategoryTheory.Differential.Linear
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Smooth.CartesianSpace
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# The smooth cartesian differential category

The objects are finite real Euclidean spaces, with all bundled `C^∞` maps as arrows.
The finite products are the sum-dimensional products of `CartesianSpace`. Hom addition is
pointwise addition of smooth maps. The differential is
`D[f](v,x) = fderiv ℝ f x v`, transported through the chosen Euclidean product coordinates.

All seven cartesian differential axioms hold as morphism equations. In particular, CD6 is
linearity in the direction and CD7 follows from symmetry of second Fréchet derivatives.
No Kock–Lawvere or infinitesimal-model axiom is assumed.

## References

* R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Cartesian differential categories*,
  Theory and Applications of Categories 22 (2009), no. 23, 622–672,
  the example after Definition 2.1.4 and Remark 2.1.3.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Applied Categorical Structures 22 (2014), no. 2, 331–417, Example 4.3.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.CartesianDifferentialCategory
open scoped BigOperators ContDiff Manifold

section AnalyticHelpers

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

private lemma fderiv_precomp_apply (f : F → G) (L : E →L[𝕜] F) (v x : E)
    (hf : DifferentiableAt 𝕜 f (L x)) :
    fderiv 𝕜 (f ∘ L) x v = fderiv 𝕜 f (L x) (L v) := by
  rw [fderiv_comp x hf L.differentiableAt, ContinuousLinearMap.fderiv]
  rfl

private lemma fderiv_postcomp_apply (f : E → F) (L : F →L[𝕜] G) (v x : E)
    (hf : DifferentiableAt 𝕜 f x) :
    fderiv 𝕜 (L ∘ f) x v = L (fderiv 𝕜 f x v) := by
  rw [fderiv_comp x L.differentiableAt hf, ContinuousLinearMap.fderiv]
  rfl

private lemma fderiv_directionFirst (f : E → F) (x : E)
    (hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (a b v : E) :
    fderiv 𝕜 (fun p : E × E ↦ fderiv 𝕜 f p.2 p.1) (v, x) (a, b) =
      fderiv 𝕜 f x a + fderiv 𝕜 (fderiv 𝕜 f) x b v := by
  have h : HasFDerivAt (fun p : E × E ↦ fderiv 𝕜 f p.2 p.1)
      ((fderiv 𝕜 f x).comp (ContinuousLinearMap.fst 𝕜 E E) +
        ((fderiv 𝕜 (fderiv 𝕜 f) x).comp (ContinuousLinearMap.snd 𝕜 E E)).flip v) (v, x) :=
    (hdf.hasFDerivAt.comp (v, x) hasFDerivAt_snd).clm_apply hasFDerivAt_fst
  rw [h.fderiv]
  rfl

end AnalyticHelpers

namespace SyntheticDifferentialGeometry.Smooth.CartesianSpace

/-- The cartesian monoidal structure has sum-dimensional products with the two coordinate
projections, and dimension zero as its terminal unit. -/
instance : CartesianMonoidalCategory CartesianSpace :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨asEmptyCone (0 : CartesianSpace), zeroIsTerminal⟩
    (fun X Y ↦
      { cone := { pt := ⟨X.dimension + Y.dimension⟩, π := (productFan X Y).π }
        isLimit := productIsLimit X Y })

/-- Hom addition is pointwise addition of bundled smooth maps, with precomposition preserving
sums and zero. -/
instance : LeftAdditive CartesianSpace where
  homMonoid X Y := inferInstanceAs (AddCommMonoid
    (ContMDiffMap 𝓘(ℝ, X.Carrier) 𝓘(ℝ, Y.Carrier) X.Carrier Y.Carrier ∞))
  comp_add f g h := by apply ContMDiffMap.ext; intro x; rfl
  comp_zero f := by apply ContMDiffMap.ext; intro x; rfl

/-- The first chosen cartesian projection reads the first Euclidean coordinate block. -/
@[simp]
lemma fst_apply (X Y : CartesianSpace) (q : (X ⊗ Y).Carrier) :
    fst X Y q = (EuclideanSpace.finAddEquivProd q).1 := rfl

/-- The second chosen cartesian projection reads the second Euclidean coordinate block. -/
@[simp]
lemma snd_apply (X Y : CartesianSpace) (q : (X ⊗ Y).Carrier) :
    snd X Y q = (EuclideanSpace.finAddEquivProd q).2 := rfl

/-- Chosen cartesian pairing concatenates the two Euclidean coordinate blocks. -/
@[simp]
lemma lift_apply {T X Y : CartesianSpace} (f : T ⟶ X) (g : T ⟶ Y) (q : T.Carrier) :
    lift f g q = EuclideanSpace.finAddEquivProd.symm (f q, g q) := rfl

/-- Smooth Cartesian spaces are cartesian left-additive: each projection is a continuous
linear coordinate projection, so preserves pointwise sums and zero. -/
instance : CartesianLeftAdditive CartesianSpace where
  fst_additive X Y := by
    constructor
    · intro T f g
      apply ContMDiffMap.ext
      intro q
      change (EuclideanSpace.finAddEquivProd (f q + g q)).1 =
        (EuclideanSpace.finAddEquivProd (f q)).1 + (EuclideanSpace.finAddEquivProd (g q)).1
      rw [map_add]
      rfl
    · intro T
      apply ContMDiffMap.ext
      intro q
      change (EuclideanSpace.finAddEquivProd (0 : (X ⊗ Y).Carrier)).1 = 0
      rw [map_zero]
      rfl
  snd_additive X Y := by
    constructor
    · intro T f g
      apply ContMDiffMap.ext
      intro q
      change (EuclideanSpace.finAddEquivProd (f q + g q)).2 =
        (EuclideanSpace.finAddEquivProd (f q)).2 + (EuclideanSpace.finAddEquivProd (g q)).2
      rw [map_add]
      rfl
    · intro T
      apply ContMDiffMap.ext
      intro q
      change (EuclideanSpace.finAddEquivProd (0 : (X ⊗ Y).Carrier)).2 = 0
      rw [map_zero]
      rfl

/-- The differential of a smooth Euclidean map is a smooth arrow on the chosen product,
given in direction-first coordinates by `D[f](v,x) = fderiv ℝ f x v`. -/
def smoothDifferential {X Y : CartesianSpace} (f : X ⟶ Y) : X ⊗ X ⟶ Y :=
  ⟨fun q ↦ fderiv ℝ f (EuclideanSpace.finAddEquivProd q).2
      (EuclideanSpace.finAddEquivProd q).1,
    (((f.contMDiff.contDiff.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_snd.comp EuclideanSpace.finAddEquivProd.contDiff)).clm_apply
        (contDiff_fst.comp EuclideanSpace.finAddEquivProd.contDiff)).contMDiff⟩

/-- The value of the smooth differential reads direction and base point from the first and
second coordinate blocks, respectively. -/
lemma smoothDifferential_apply {X Y : CartesianSpace} (f : X ⟶ Y) (q : (X ⊗ X).Carrier) :
    smoothDifferential f q = fderiv ℝ f (EuclideanSpace.finAddEquivProd q).2
      (EuclideanSpace.finAddEquivProd q).1 := rfl

/-- At the concatenation of a direction `v` and point `x`, the smooth differential is `df_x(v)`. -/
lemma smoothDifferential_pair {X Y : CartesianSpace} (f : X ⟶ Y) (v x : X.Carrier) :
    smoothDifferential f (EuclideanSpace.finAddEquivProd.symm (v, x)) = fderiv ℝ f x v := by
  rw [smoothDifferential_apply, ContinuousLinearEquiv.apply_symm_apply]

private lemma differentiableAt_fderiv {X Y : CartesianSpace} (f : X ⟶ Y) (x : X.Carrier) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  ((f.contMDiff.contDiff.fderiv_right (m := 1) (by simp)).differentiable
    one_ne_zero).differentiableAt

/-- In the four direction-first coordinate blocks, the full second smooth differential is
`D²f((a,b),(v,x)) = df_x(a) + d(df)_x(b)(v)`. All coordinate transports are the chosen
Euclidean product equivalences. -/
lemma secondDifferential_pair {X Y : CartesianSpace} (f : X ⟶ Y) (a b v x : X.Carrier) :
    smoothDifferential (smoothDifferential f)
      (EuclideanSpace.finAddEquivProd.symm
        (EuclideanSpace.finAddEquivProd.symm (a, b),
          EuclideanSpace.finAddEquivProd.symm (v, x))) =
      fderiv ℝ f x a + fderiv ℝ (fderiv ℝ f) x b v := by
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := X.dimension) (m := X.dimension)
  let df : X.Carrier × X.Carrier → Y.Carrier := fun p ↦ fderiv ℝ f p.2 p.1
  have hD : DifferentiableAt ℝ df (v, x) :=
    (((f.contMDiff.contDiff.fderiv_right (m := 1) (by simp)).comp contDiff_snd).clm_apply
      contDiff_fst).differentiable one_ne_zero |>.differentiableAt
  rw [smoothDifferential_pair]
  change fderiv ℝ (df ∘ e.toContinuousLinearMap) (e.symm (v, x)) (e.symm (a, b)) = _
  rw [fderiv_precomp_apply df e.toContinuousLinearMap _ _ (by
    simpa only [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] using hD)]
  simp only [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
  exact fderiv_directionFirst f x (differentiableAt_fderiv f x) a b v

private lemma smoothDifferential_fst (X Y : CartesianSpace) :
    smoothDifferential (fst X Y) = fst (X ⊗ Y) (X ⊗ Y) ≫ fst X Y := by
  let L : (X ⊗ Y).Carrier →L[ℝ] X.Carrier :=
    (ContinuousLinearMap.fst ℝ X.Carrier Y.Carrier).comp
      EuclideanSpace.finAddEquivProd.toContinuousLinearMap
  apply ContMDiffMap.ext
  intro q
  change fderiv ℝ L (EuclideanSpace.finAddEquivProd q).2
    (EuclideanSpace.finAddEquivProd q).1 = _
  rw [ContinuousLinearMap.fderiv]
  rfl

private lemma smoothDifferential_snd (X Y : CartesianSpace) :
    smoothDifferential (snd X Y) = fst (X ⊗ Y) (X ⊗ Y) ≫ snd X Y := by
  let L : (X ⊗ Y).Carrier →L[ℝ] Y.Carrier :=
    (ContinuousLinearMap.snd ℝ X.Carrier Y.Carrier).comp
      EuclideanSpace.finAddEquivProd.toContinuousLinearMap
  apply ContMDiffMap.ext
  intro q
  change fderiv ℝ L (EuclideanSpace.finAddEquivProd q).2
    (EuclideanSpace.finAddEquivProd q).1 = _
  rw [ContinuousLinearMap.fderiv]
  rfl

private lemma smoothDifferential_lift {T X Y : CartesianSpace} (f : T ⟶ X) (g : T ⟶ Y) :
    smoothDifferential (lift f g) = lift (smoothDifferential f) (smoothDifferential g) := by
  apply ContMDiffMap.ext
  intro q
  let v := (EuclideanSpace.finAddEquivProd q).1
  let x := (EuclideanSpace.finAddEquivProd q).2
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := X.dimension) (m := Y.dimension)
  have hf : DifferentiableAt ℝ f x :=
    (f.contMDiff.contDiff.differentiable (by simp)).differentiableAt
  have hg : DifferentiableAt ℝ g x :=
    (g.contMDiff.contDiff.differentiable (by simp)).differentiableAt
  change fderiv ℝ (e.symm.toContinuousLinearMap ∘ fun y ↦ (f y, g y)) x v =
    e.symm (fderiv ℝ f x v, fderiv ℝ g x v)
  rw [fderiv_postcomp_apply _ e.symm.toContinuousLinearMap v x (hf.prodMk hg),
    hf.fderiv_prodMk hg]
  rfl

/-- Smooth maps between finite real Euclidean spaces satisfy CD1–CD7 with the direction-first
Fréchet differential. The second differential is linear in the first direction and symmetric
in the two base-point directions. -/
instance : CartesianDifferentialCategory CartesianSpace where
  differential := smoothDifferential
  differential_add f g := by
    apply ContMDiffMap.ext
    intro q
    exact DFunLike.congr_fun (fderiv_add
      (f.contMDiff.contDiff.differentiable (by simp)).differentiableAt
      (g.contMDiff.contDiff.differentiable (by simp)).differentiableAt)
        (EuclideanSpace.finAddEquivProd q).1
  differential_zero X Y := by
    apply ContMDiffMap.ext
    intro q
    change fderiv ℝ (fun _ : X.Carrier ↦ (0 : Y.Carrier))
      (EuclideanSpace.finAddEquivProd q).2 (EuclideanSpace.finAddEquivProd q).1 = 0
    simp
  direction_add f a b x := by
    apply ContMDiffMap.ext
    intro q
    change smoothDifferential f (lift (a + b) x q) =
      smoothDifferential f (lift a x q) + smoothDifferential f (lift b x q)
    simp only [lift_apply, smoothDifferential_pair]
    exact (fderiv ℝ f (x q)).map_add (a q) (b q)
  direction_zero f x := by
    apply ContMDiffMap.ext
    intro q
    change smoothDifferential f (lift 0 x q) = 0
    rw [lift_apply, smoothDifferential_pair]
    exact (fderiv ℝ f (x q)).map_zero
  differential_id X := by
    apply ContMDiffMap.ext
    intro q
    change fderiv ℝ (id : X.Carrier → X.Carrier) (EuclideanSpace.finAddEquivProd q).2
      (EuclideanSpace.finAddEquivProd q).1 = _
    rw [fderiv_id]
    rfl
  differential_fst X Y := by exact smoothDifferential_fst X Y
  differential_snd X Y := by exact smoothDifferential_snd X Y
  differential_lift f g := by exact smoothDifferential_lift f g
  differential_comp f g := by
    apply ContMDiffMap.ext
    intro q
    change smoothDifferential (f ≫ g) q =
      smoothDifferential g (lift (smoothDifferential f) (snd _ _ ≫ f) q)
    rw [lift_apply, smoothDifferential_pair]
    exact DFunLike.congr_fun (fderiv_comp (EuclideanSpace.finAddEquivProd q).2
      (g.contMDiff.contDiff.differentiable (by simp)).differentiableAt
      (f.contMDiff.contDiff.differentiable (by simp)).differentiableAt)
        (EuclideanSpace.finAddEquivProd q).1
  direction_linear f a b x := by
    apply ContMDiffMap.ext
    intro q
    change smoothDifferential (smoothDifferential f)
        (EuclideanSpace.finAddEquivProd.symm
          (EuclideanSpace.finAddEquivProd.symm (a q, 0),
            EuclideanSpace.finAddEquivProd.symm (b q, x q))) =
      smoothDifferential f (EuclideanSpace.finAddEquivProd.symm (a q, x q))
    rw [secondDifferential_pair, smoothDifferential_pair]
    simp
  direction_symm f a b x := by
    apply ContMDiffMap.ext
    intro q
    change smoothDifferential (smoothDifferential f)
        (EuclideanSpace.finAddEquivProd.symm
          (EuclideanSpace.finAddEquivProd.symm (0, a q),
            EuclideanSpace.finAddEquivProd.symm (b q, x q))) =
      smoothDifferential (smoothDifferential f)
        (EuclideanSpace.finAddEquivProd.symm
          (EuclideanSpace.finAddEquivProd.symm (0, b q),
            EuclideanSpace.finAddEquivProd.symm (a q, x q)))
    rw [secondDifferential_pair, secondDifferential_pair]
    have hs : IsSymmSndFDerivAt ℝ f (x q) :=
      f.contMDiff.contDiff.contDiffAt.isSymmSndFDerivAt
        (by simp [minSmoothness_of_isRCLikeNormedField])
    simpa using hs.eq (a q) (b q)

/-- In the standard Euclidean coordinates, the differential is the Jacobian matrix applied
to the direction. Its `(j,i)` entry is the derivative of the `j`th coordinate function in
the `i`th standard basis direction. This formula also includes dimension zero. -/
lemma differential_coordinate {X Y : CartesianSpace} (f : X ⟶ Y) (v x : X.Carrier)
    (j : Fin Y.dimension) :
    smoothDifferential f (EuclideanSpace.finAddEquivProd.symm (v, x)) j =
      ∑ i : Fin X.dimension,
        fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single i 1) * v i := by
  have hv : (∑ i : Fin X.dimension, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin X.dimension) ℝ).sum_repr v
  let L : Y.Carrier →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin Y.dimension ↦ ℝ) j
  have hf : DifferentiableAt ℝ f x :=
    (f.contMDiff.contDiff.differentiable (by simp)).differentiableAt
  have hc (i : Fin X.dimension) :
      fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single i 1) =
        L (fderiv ℝ f x (EuclideanSpace.single i 1)) :=
    fderiv_postcomp_apply f L _ x hf
  rw [smoothDifferential_pair]
  change L (fderiv ℝ f x v) = _
  calc
    L (fderiv ℝ f x v) =
        L (fderiv ℝ f x (∑ i : Fin X.dimension, v i • EuclideanSpace.single i (1 : ℝ))) :=
      congrArg (fun w ↦ L (fderiv ℝ f x w)) hv.symm
    _ = ∑ i : Fin X.dimension, v i • L (fderiv ℝ f x (EuclideanSpace.single i 1)) := by
      rw [map_sum, map_sum]
      simp only [map_smul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hc i, smul_eq_mul, mul_comm]

/-- The cartesian differential operator on smooth Cartesian spaces is `smoothDifferential`. -/
lemma differential_eq {X Y : CartesianSpace} (f : X ⟶ Y) :
    differential f = smoothDifferential f := rfl

/-- Smooth maps between finite real Euclidean spaces admit a cartesian differential structure
with `D[f](v,x) = df_x(v)`. In standard coordinates this same operator is the Jacobian matrix
applied to `v`, whose `(j,i)` entry is the derivative of the `j`th coordinate function in the
`i`th standard basis direction. The structure satisfies CD1–CD7. -/
theorem smooth_cartesian_differential_category :
    ∃ model : CartesianDifferentialCategory CartesianSpace,
      (∀ {X Y : CartesianSpace} (f : X ⟶ Y) (v x : X.Carrier),
        @CartesianDifferentialCategory.differential CartesianSpace _ _ _ _ model X Y f
          (EuclideanSpace.finAddEquivProd.symm (v, x)) = fderiv ℝ f x v) ∧
      (∀ {X Y : CartesianSpace} (f : X ⟶ Y) (v x : X.Carrier) (j : Fin Y.dimension),
        @CartesianDifferentialCategory.differential CartesianSpace _ _ _ _ model X Y f
          (EuclideanSpace.finAddEquivProd.symm (v, x)) j =
            ∑ i : Fin X.dimension,
              fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single i 1) * v i) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · exact smoothDifferential_pair
  · exact differential_coordinate

end SyntheticDifferentialGeometry.Smooth.CartesianSpace
