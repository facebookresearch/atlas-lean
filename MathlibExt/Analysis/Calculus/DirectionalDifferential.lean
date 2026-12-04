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

/-!
# Direction-first differentials in normed spaces

`directionalDifferential 𝕜 f (v,x) = fderiv 𝕜 f x v` places the direction before the base
point. The first-order rules use only the stated differentiability hypotheses. The full second
formula needs differentiability of the derivative family at the base point; symmetry is a
separate hypothesis. No finite-dimensionality or completeness is imposed.

## References

* R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Cartesian differential categories*,
  Theory and Applications of Categories 22 (2009), no. 23, 622–672, Definition 2.1.1.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Applied Categorical Structures 22 (2014), no. 2, 331–417, Example 4.3.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

universe uK uE uF uG

variable (𝕜 : Type uK) [NontriviallyNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The direction-first differential of `f : E → F` is `(v,x) ↦ fderiv 𝕜 f x v`.
At a point where the Fréchet derivative does not exist, it uses the zero derivative. -/
def directionalDifferential (f : E → F) : E × E → F :=
  fun p ↦ fderiv 𝕜 f p.2 p.1

namespace DirectionalDifferential

variable {𝕜} {f g : E → F} {v w x : E}

/-- The direction-first differential is additive in its direction, even at points where
`fderiv` is defined to be zero. -/
lemma add_direction (f : E → F) (v w x : E) :
    directionalDifferential 𝕜 f (v + w, x) =
      directionalDifferential 𝕜 f (v, x) + directionalDifferential 𝕜 f (w, x) :=
  (fderiv 𝕜 f x).map_add v w

/-- The direction-first differential vanishes in the zero direction. -/
@[simp]
lemma zero_direction (f : E → F) (x : E) : directionalDifferential 𝕜 f (0, x) = 0 :=
  (fderiv 𝕜 f x).map_zero

/-- The differential of a sum is the sum of the differentials when both summands are
differentiable at the stated base point. -/
lemma add (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) (v : E) :
    directionalDifferential 𝕜 (fun y ↦ f y + g y) (v, x) =
      directionalDifferential 𝕜 f (v, x) + directionalDifferential 𝕜 g (v, x) :=
  DFunLike.congr_fun (fderiv_add hf hg) v

/-- The differential of the zero function is zero. -/
@[simp]
lemma zero (p : E × E) : directionalDifferential 𝕜 (fun _ : E ↦ (0 : F)) p = 0 := by
  simp [directionalDifferential]

/-- The direction-first differential of the identity returns the direction. -/
@[simp]
lemma id (p : E × E) : directionalDifferential 𝕜 (_root_.id : E → E) p = p.1 := by
  simp [directionalDifferential]

/-- The direction-first differential of a continuous linear map is that map on the direction. -/
@[simp]
lemma clm (L : E →L[𝕜] F) (p : E × E) : directionalDifferential 𝕜 L p = L p.1 := by
  simp [directionalDifferential, ContinuousLinearMap.fderiv]

variable {G : Type uG} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The direction-first chain rule: `D(g ∘ f)(v,x) = Dg(Df(v,x), f(x))`. -/
lemma comp {g : F → G} (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g (f x)) (v : E) :
    directionalDifferential 𝕜 (g ∘ f) (v, x) =
      directionalDifferential 𝕜 g (directionalDifferential 𝕜 f (v, x), f x) := by
  simp only [directionalDifferential, fderiv_comp x hg hf, ContinuousLinearMap.comp_apply]

/-- A continuous linear map on the output commutes with the direction-first differential,
provided the input map is differentiable at the base point. -/
lemma postcompose (hf : DifferentiableAt 𝕜 f x) (L : F →L[𝕜] G) (v : E) :
    directionalDifferential 𝕜 (L ∘ f) (v, x) =
      L (directionalDifferential 𝕜 f (v, x)) := by
  rw [comp hf L.differentiableAt]
  exact clm L _

/-- Precomposing with a continuous linear map applies it to both the direction and the base
point in the direction-first differential. -/
lemma precompose {f : F → G} (L : E →L[𝕜] F) (v x : E)
    (hf : DifferentiableAt 𝕜 f (L x)) :
    directionalDifferential 𝕜 (f ∘ L) (v, x) =
      directionalDifferential 𝕜 f (L v, L x) := by
  rw [comp L.differentiableAt hf, clm]

/-- The differential of a pair consists of the two component differentials. -/
lemma prod {g : E → G} (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) (v : E) :
    directionalDifferential 𝕜 (fun y ↦ (f y, g y)) (v, x) =
      (directionalDifferential 𝕜 f (v, x), directionalDifferential 𝕜 g (v, x)) := by
  simp only [directionalDifferential, hf.fderiv_prodMk hg, ContinuousLinearMap.prod_apply]

/-- A `C^n` map has a `C^m` direction-first differential whenever `m + 1 ≤ n`. -/
lemma contDiff {m n : ℕ∞ω} (hf : ContDiff 𝕜 n f) (hmn : m + 1 ≤ n) :
    ContDiff 𝕜 m (directionalDifferential 𝕜 f) :=
  ((hf.fderiv_right hmn).comp contDiff_snd).clm_apply contDiff_fst

/-- If the derivative family of `f` is differentiable at `x`, the derivative of
`(v,x) ↦ df_x(v)` is the linear map `(a,b) ↦ df_x(a) + d(df)_x(b)(v)`. -/
lemma hasFDerivAt (hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (v : E) :
    HasFDerivAt (directionalDifferential 𝕜 f)
      ((fderiv 𝕜 f x).comp (ContinuousLinearMap.fst 𝕜 E E) +
        ((fderiv 𝕜 (fderiv 𝕜 f) x).comp (ContinuousLinearMap.snd 𝕜 E E)).flip v)
      (v, x) :=
  (hdf.hasFDerivAt.comp (v, x) hasFDerivAt_snd).clm_apply hasFDerivAt_fst

/-- The full second differential in direction-first coordinates:
`D²f((a,b),(v,x)) = df_x(a) + d(df)_x(b)(v)`. -/
lemma second_apply (hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (a b v : E) :
    directionalDifferential 𝕜 (directionalDifferential 𝕜 f) ((a, b), (v, x)) =
      fderiv 𝕜 f x a + fderiv 𝕜 (fderiv 𝕜 f) x b v := by
  change fderiv 𝕜 (directionalDifferential 𝕜 f) (v, x) (a, b) = _
  rw [(hasFDerivAt hdf v).fderiv]
  rfl

/-- The second differential in the direction variable alone recovers the first differential.
The derivative family is required to be differentiable only at the given base point. -/
lemma second_direction (hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (a v : E) :
    directionalDifferential 𝕜 (directionalDifferential 𝕜 f) ((a, 0), (v, x)) =
      directionalDifferential 𝕜 f (a, x) := by
  rw [second_apply hdf]
  simp [directionalDifferential]

/-- Symmetry of the derivative family gives the symmetry axiom for the direction-first
second differential. No symmetry is assumed from the field alone. -/
lemma second_symm (hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x)
    (hsym : IsSymmSndFDerivAt 𝕜 f x) (a b : E) :
    directionalDifferential 𝕜 (directionalDifferential 𝕜 f) ((0, a), (b, x)) =
      directionalDifferential 𝕜 (directionalDifferential 𝕜 f) ((0, b), (a, x)) := by
  rw [second_apply hdf, second_apply hdf]
  simpa using hsym.eq a b

end DirectionalDifferential
