/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.DirectionalDifferential
import Mathlib.Tactic.NormNum

/-!
# Consumers of direction-first differentials

The abstract clients retain independent field, input and output universes, and impose no
finite-dimensionality or completeness. Numerical clients use the square and a mixed product.
-/

open scoped ContDiff

universe uK uE uF uG

namespace DirectionalDifferentialTest

section General

variable {𝕜 : Type uK} [NontriviallyNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type uG} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f g : E → F} {x : E}

example (v w x : E) : directionalDifferential 𝕜 f (v + w, x) =
    directionalDifferential 𝕜 f (v, x) + directionalDifferential 𝕜 f (w, x) :=
  DirectionalDifferential.add_direction f v w x

example : directionalDifferential 𝕜 f (0, x) = 0 :=
  DirectionalDifferential.zero_direction f x

example (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) (v : E) :
    directionalDifferential 𝕜 (fun y ↦ f y + g y) (v, x) =
      directionalDifferential 𝕜 f (v, x) + directionalDifferential 𝕜 g (v, x) :=
  DirectionalDifferential.add hf hg v

example (p : E × E) : directionalDifferential 𝕜 (fun _ : E ↦ (0 : F)) p = 0 :=
  DirectionalDifferential.zero p

example (p : E × E) : directionalDifferential 𝕜 (_root_.id : E → E) p = p.1 :=
  DirectionalDifferential.id p

example (L : E →L[𝕜] F) (p : E × E) : directionalDifferential 𝕜 L p = L p.1 :=
  DirectionalDifferential.clm L p

example {g : F → G} (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g (f x)) (v : E) :
    directionalDifferential 𝕜 (g ∘ f) (v, x) =
      directionalDifferential 𝕜 g (directionalDifferential 𝕜 f (v, x), f x) :=
  DirectionalDifferential.comp hf hg v

example (hf : DifferentiableAt 𝕜 f x) (L : F →L[𝕜] G) (v : E) :
    directionalDifferential 𝕜 (L ∘ f) (v, x) = L (directionalDifferential 𝕜 f (v, x)) :=
  DirectionalDifferential.postcompose hf L v

example {f : F → G} (L : E →L[𝕜] F) (v x : E) (hf : DifferentiableAt 𝕜 f (L x)) :
    directionalDifferential 𝕜 (f ∘ L) (v, x) = directionalDifferential 𝕜 f (L v, L x) :=
  DirectionalDifferential.precompose L v x hf

example {g : E → G} (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) (v : E) :
    directionalDifferential 𝕜 (fun y ↦ (f y, g y)) (v, x) =
      (directionalDifferential 𝕜 f (v, x), directionalDifferential 𝕜 g (v, x)) :=
  DirectionalDifferential.prod hf hg v

example {m n : ℕ∞ω} (hf : ContDiff 𝕜 n f) (hmn : m + 1 ≤ n) :
    ContDiff 𝕜 m (directionalDifferential 𝕜 f) := DirectionalDifferential.contDiff hf hmn

example (hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (v : E) :
    HasFDerivAt (directionalDifferential 𝕜 f)
      ((fderiv 𝕜 f x).comp (ContinuousLinearMap.fst 𝕜 E E) +
        ((fderiv 𝕜 (fderiv 𝕜 f) x).comp (ContinuousLinearMap.snd 𝕜 E E)).flip v) (v, x) :=
  DirectionalDifferential.hasFDerivAt hdf v

example (hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (a b v : E) :
    directionalDifferential 𝕜 (directionalDifferential 𝕜 f) ((a, b), (v, x)) =
      fderiv 𝕜 f x a + fderiv 𝕜 (fderiv 𝕜 f) x b v :=
  DirectionalDifferential.second_apply hdf a b v

example (hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (a v : E) :
    directionalDifferential 𝕜 (directionalDifferential 𝕜 f) ((a, 0), (v, x)) =
      directionalDifferential 𝕜 f (a, x) := DirectionalDifferential.second_direction hdf a v

example (hdf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (hsym : IsSymmSndFDerivAt 𝕜 f x)
    (a b : E) :
    directionalDifferential 𝕜 (directionalDifferential 𝕜 f) ((0, a), (b, x)) =
      directionalDifferential 𝕜 (directionalDifferential 𝕜 f) ((0, b), (a, x)) :=
  DirectionalDifferential.second_symm hdf hsym a b

end General

private lemma square_differential (v x : ℝ) :
    directionalDifferential ℝ (fun y : ℝ ↦ y * y) (v, x) = (2 * x) * v := by
  change fderiv ℝ (fun y : ℝ ↦ y * y) x v = _
  rw [fderiv_fun_mul differentiableAt_id differentiableAt_id, fderiv_fun_id]
  change x * v + x * v = (2 * x) * v
  ring

example : directionalDifferential ℝ (fun y : ℝ ↦ y * y) (2, 3) = 12 := by
  rw [square_differential]
  norm_num

example : directionalDifferential ℝ (_root_.id : ℝ → ℝ) (2, 7) = 2 :=
  DirectionalDifferential.id _

example : directionalDifferential ℝ (fun p : ℝ × ℝ ↦ p.1 * p.2) ((2, 3), (5, 7)) = 29 := by
  change fderiv ℝ (fun p : ℝ × ℝ ↦ p.1 * p.2) (5, 7) (2, 3) = 29
  rw [fderiv_fun_mul differentiableAt_fst differentiableAt_snd]
  norm_num [fderiv_fst, fderiv_snd]

#print axioms DirectionalDifferential.second_apply
#print axioms DirectionalDifferential.second_symm

end DirectionalDifferentialTest
