/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.MetricSpace.Similarity
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Similarity transformations of point families

For real normed spaces `E` and `F`, a scale `c : ℝ`, a linear isometry `Q : E →ₗᵢ[ℝ] F` and a
translation `t : F`, the map `x ↦ c • Q x + t` multiplies every distance by `|c|`. Applied to a
family of points `v : ι → E`, it gives Mathlib's relations `Congruent` (equal pairwise distances)
and `Similar` (pairwise distances proportional with a nonzero ratio). For `c ≠ 0` the map is
Mathlib's dilation `DilationEquiv.smulTorsor t hc` (of ratio `‖c‖₊`) after the isometry `Q`, so
`congruent_linearIsometry_add` and `similar_smul_linearIsometry_add` are the special cases of
Mathlib's `Congruent.comp_left` and `Similar.comp_left` for these maps.

## Main results

* `dist_smul_linearIsometry_add`: `dist (c • Q x + t) (c • Q y + t) = |c| * dist x y`.
* `congruent_linearIsometry_add`: the image of a family under `x ↦ Q x + t` is congruent to the
  family.
* `similar_smul_linearIsometry_add`: for `c ≠ 0`, the image of a family under `x ↦ c • Q x + t`
  is similar to the family.
* `congruent_smul_linearIsometry_add_iff`: for a family with two distinct points, its image under
  `x ↦ c • Q x + t` is congruent to it if and only if `|c| = 1`.

## References

* I. P. Egorov, "Similarity", *Encyclopedia of Mathematics*, Springer and the European
  Mathematical Society, <https://encyclopediaofmath.org/index.php?title=Similarity&oldid=31636>.
-/

public section

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Distances under a similarity transformation.** For real normed spaces `E` and `F`, every
scale `c : ℝ`, linear isometry `Q : E →ₗᵢ[ℝ] F`, translation `t : F` and points `x y : E`, the
map `x ↦ c • Q x + t` multiplies the distance of `x` and `y` by `|c|`:
`dist (c • Q x + t) (c • Q y + t) = |c| * dist x y`.

Source: I. P. Egorov, "Similarity", Encyclopedia of Mathematics,
<https://encyclopediaofmath.org/index.php?title=Similarity&oldid=31636>, first paragraph (a
similarity multiplies every distance by its coefficient) and third paragraph (every similarity is
a motion composed with a homothety of positive coefficient). -/
theorem dist_smul_linearIsometry_add (c : ℝ) (Q : E →ₗᵢ[ℝ] F) (t : F) (x y : E) :
    dist (c • Q x + t) (c • Q y + t) = |c| * dist x y := by
  rw [dist_add_right, dist_smul₀, Q.isometry.dist_eq, Real.norm_eq_abs]

/-- **Rigid motions preserve pairwise distances.** For real normed spaces `E` and `F`, every
linear isometry `Q : E →ₗᵢ[ℝ] F`, translation `t : F` and family of points `v : ι → E`, the
family `i ↦ Q (v i) + t` is congruent to `v`: all its pairwise distances are those of `v`. This
is Mathlib's `Congruent.comp_left` for the isometry `x ↦ Q x + t`.

Source: I. P. Egorov, "Similarity", Encyclopedia of Mathematics,
<https://encyclopediaofmath.org/index.php?title=Similarity&oldid=31636>, second paragraph (an
isometric mapping is a similarity with coefficient one). -/
theorem congruent_linearIsometry_add (Q : E →ₗᵢ[ℝ] F) (t : F) (v : ι → E) :
    Congruent (fun i => Q (v i) + t) v :=
  (Congruent.refl v).comp_left ((IsometryEquiv.addRight t).isometry.comp Q.isometry)

/-- **Similarity transformations give similar families.** For real normed spaces `E` and `F`,
every nonzero scale `c : ℝ`, linear isometry `Q : E →ₗᵢ[ℝ] F`, translation `t : F` and family of
points `v : ι → E`, the family `i ↦ c • Q (v i) + t` is similar to `v`, with ratio `|c|`. This
is Mathlib's `Similar.comp_left` for the dilation `DilationEquiv.smulTorsor t hc` after `Q`.

Source: I. P. Egorov, "Similarity", Encyclopedia of Mathematics,
<https://encyclopediaofmath.org/index.php?title=Similarity&oldid=31636>, first paragraph (a
similarity multiplies every distance by its coefficient; figures related by a similarity are
similar). -/
theorem similar_smul_linearIsometry_add {c : ℝ} (hc : c ≠ 0) (Q : E →ₗᵢ[ℝ] F) (t : F)
    (v : ι → E) : Similar (fun i => c • Q (v i) + t) v :=
  ((Similar.refl v).comp_isometry_left Q.isometry).comp_left (DilationEquiv.smulTorsor t hc)

/-- **A similarity transformation is a congruence exactly at scale one.** For real normed spaces
`E` and `F`, every scale `c : ℝ`, linear isometry `Q : E →ₗᵢ[ℝ] F`, translation `t : F` and
family of points `v : ι → E` with two distinct points `v i ≠ v j`, the family
`k ↦ c • Q (v k) + t` is congruent to `v` if and only if `|c| = 1`.

Source: I. P. Egorov, "Similarity", Encyclopedia of Mathematics,
<https://encyclopediaofmath.org/index.php?title=Similarity&oldid=31636>, first and second
paragraphs (a similarity multiplies every distance by its coefficient, and an isometric mapping
is a similarity with coefficient one). -/
theorem congruent_smul_linearIsometry_add_iff (c : ℝ) (Q : E →ₗᵢ[ℝ] F) (t : F) {v : ι → E}
    {i j : ι} (hij : v i ≠ v j) : Congruent (fun k => c • Q (v k) + t) v ↔ |c| = 1 := by
  constructor
  · intro h
    have h1 : dist (c • Q (v i) + t) (c • Q (v j) + t) = dist (v i) (v j) := h.dist_eq i j
    rw [dist_smul_linearIsometry_add] at h1
    exact mul_right_cancel₀ (dist_ne_zero.mpr hij) (h1.trans (one_mul _).symm)
  · intro hc
    exact Congruent.of_dist_eq fun k l => by rw [dist_smul_linearIsometry_add, hc, one_mul]
