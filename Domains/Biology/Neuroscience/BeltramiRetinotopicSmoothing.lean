/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.Beltrami
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases

/-!
# No-flip constraints for retinotopic smoothing

Source points are cortical coordinates in a planar conformal chart; vertex data are visual
coordinates. We use an affine interpolant on each positively oriented face. Only orientation
on individual faces is asserted: no global injectivity or existence of an optimizer is assumed.
-/

@[expose] public section

noncomputable section

namespace RetinotopicSmoothing

open Complex Complex.Beltrami MeasureTheory
open scoped ENNReal NNReal

/-- The edge frame of an ordered planar triangle `p` maps `x + iy` to
`x (p₁ - p₀) + y (p₂ - p₀)`. Its real determinant is twice the signed area.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, S3 Text, Eqs. (S1)–(S2);
reference-triangle form derived here. -/
def edgeFrame (p : Fin 3 → ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (p 1 - p 0) + imCLM.smulRight (p 2 - p 0)

/-- The determinant of an ordered triangle's edge frame is the planar cross product of its
edges, with positive sign for counterclockwise order even if the origin is outside the triangle.

Sources: Derived here from the signed-area test in Tu et al. (2021),
doi:10.1371/journal.pcbi.1009216, Fig. 2 and S3 Text. -/
theorem det_edgeFrame (p : Fin 3 → ℂ) : (edgeFrame p).toLinearMap.det =
    (p 1 - p 0).re * (p 2 - p 0).im - (p 2 - p 0).re * (p 1 - p 0).im := by
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, edgeFrame]

/-- The face data needed from a cortical mesh: a shared vertex position `u`, three ordered
vertex indices per face, and a strictly positive signed area in the source chart for each.
No incidence or global embedding condition is needed for the facewise test.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Model discretization and Fig. 5A. -/
structure Mesh (V T : Type*) where
  /-- Planar positions of the cortical vertices.

  Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Fig. 5A. -/
  u : V → ℂ
  /-- Ordered vertex indices of a triangular face.

  Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, S3 Text, Eq. (S1). -/
  corner : T → Fin 3 → V
  /-- Each source face has counterclockwise, noncollinear vertices.

  Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Fig. 2. -/
  positive : ∀ t, 0 < (edgeFrame (u ∘ corner t)).toLinearMap.det

/-- The coefficient update in the topological projection step shrinks a coefficient of norm
above one to `μ/(|μ|+ε)` with `ε > 0`, leaving all other coefficients, including norm one, fixed.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, “Solving the second subproblem:
Topological projection,” p. 10. -/
def chopped (ε : {r : ℝ // 0 < r}) (μ : ℂ) : ℂ :=
  if 1 < ‖μ‖ then μ / ((‖μ‖ + ε.val : ℝ) : ℂ) else μ

/-- With `ε > 0`, the updated coefficient has norm below one exactly when its original
norm was not one; the strict trigger does not repair the equality case.

Sources: Derived here from the topological projection in Tu et al. (2021),
doi:10.1371/journal.pcbi.1009216, p. 10. -/
theorem norm_chopped_lt_one_iff (ε : {r : ℝ // 0 < r}) (μ : ℂ) :
    ‖chopped ε μ‖ < 1 ↔ ‖μ‖ ≠ 1 := by
  by_cases h : 1 < ‖μ‖
  · have hd := add_pos_of_nonneg_of_pos (norm_nonneg μ) ε.property
    have hμ : chopped ε μ = μ / ((‖μ‖ + ε.val : ℝ) : ℂ) := by simp [chopped, h]
    rw [hμ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, div_lt_one hd]
    exact iff_of_true (lt_add_of_pos_right _ ε.property) h.ne'
  · have hμ : chopped ε μ = μ := by simp [chopped, h]
    rw [hμ]
    exact ⟨ne_of_lt, lt_of_le_of_ne (le_of_not_gt h)⟩

namespace Mesh

/-- On a positively oriented source face, the edge frame gives a real-linear equivalence
from the reference plane to the cortical parameter plane: `x + iy ↦ x (u₁-u₀) + y (u₂-u₀)`.

Sources: Derived here from Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, S3 Text. -/
def sourceFrame {V T : Type*} (M : Mesh V T) (t : T) : ℂ ≃L[ℝ] ℂ :=
  (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr (M.positive t).ne')).toContinuousLinearEquiv

private theorem sourceFrame_apply {V T : Type*} (M : Mesh V T) (t : T) (z : ℂ) :
    M.sourceFrame t z = edgeFrame (M.u ∘ M.corner t) z :=
  LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr (M.positive t).ne') z

/-- For mesh `M`, proposed visual coordinates `v` and face `t`, its affine differential is
`[v₁-v₀,v₂-v₀] [u₁-u₀,u₂-u₀]⁻¹` in real coordinates. The source frame is invertible by the
mesh's strictly positive source orientation; the target face may be flipped or collapsed.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, S3 Text, Eqs. (S1)–(S2). -/
def faceDifferential {V T : Type*} (M : Mesh V T) (v : V → ℂ) (t : T) : ℂ →L[ℝ] ℂ :=
  (edgeFrame (v ∘ M.corner t)).comp (M.sourceFrame t).symm.toContinuousLinearMap

private theorem map_frame {V T : Type*} (M : Mesh V T) (v : V → ℂ) (t : T) (z : ℂ) :
    M.faceDifferential v t (edgeFrame (M.u ∘ M.corner t) z) = edgeFrame (v ∘ M.corner t) z := by
  rw [← M.sourceFrame_apply]
  simp [faceDifferential]

/-- The affine extension on a positively oriented source face has value
`v₀ + D(z-u₀)` at `z`, with `D` its face differential. The triangle uses the restriction
of this affine map to the convex hull of the three source vertices.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, S3 Text, Eq. (S1). -/
def faceMap {V T : Type*} (M : Mesh V T) (v : V → ℂ) (t : T) (z : ℂ) : ℂ :=
  v (M.corner t 0) + M.faceDifferential v t (z - M.u (M.corner t 0))

/-- On every corner of a source mesh face, its affine extension returns the proposed
visual coordinate at that shared vertex, including for degenerate target triangles.

Hypothesis: the source triangle has strictly positive signed area (`M.positive t`).

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, S3 Text, Eq. (S1). -/
theorem faceMap_corner {V T : Type*} (M : Mesh V T) (v : V → ℂ) (t : T) (i : Fin 3) :
    M.faceMap v t (M.u (M.corner t i)) = v (M.corner t i) := by
  have h₁ := M.map_frame v t 1
  have h₂ := M.map_frame v t I
  simp [edgeFrame] at h₁ h₂
  fin_cases i <;> simp [faceMap, h₁, h₂]

/-- At every point of the affine face extension, its real derivative is the same face
matrix. In particular its Beltrami coefficient, wherever defined, is constant on the face.

Hypothesis: the source triangle has strictly positive signed area (`M.positive t`).

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Discrete Beltrami coefficient
computation and S3 Text, Eq. (S2). -/
theorem fderiv_faceMap {V T : Type*} (M : Mesh V T) (v : V → ℂ) (t : T) (z : ℂ) :
    fderiv ℝ (M.faceMap v t) z = M.faceDifferential v t := by
  have h := (M.faceDifferential v t).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const (M.u (M.corner t 0)))
  exact (h.const_add (v (M.corner t 0))).fderiv

/-- On a positively oriented source mesh face, the image signed double area equals
the differential's determinant times the source signed double area, even for a collapse.

Sources: Derived here from Tu et al. (2021), doi:10.1371/journal.pcbi.1009216,
Fig. 2 and S3 Text, Eq. (S1). -/
theorem det_target {V T : Type*} (M : Mesh V T) (v : V → ℂ) (t : T) :
    (edgeFrame (v ∘ M.corner t)).toLinearMap.det =
      (M.faceDifferential v t).toLinearMap.det *
        (edgeFrame (M.u ∘ M.corner t)).toLinearMap.det := by
  rw [← LinearMap.det_comp]
  congr 1
  ext z
  exact (M.map_frame v t z).symm

/-- For a positively ordered source face with nonzero complex-linear differential part,
its image is flipped (negative signed area) exactly when its coefficient has norm above one.

Hypotheses: the source face has positive signed area and its differential has `dz ≠ 0`.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Fig. 2. -/
theorem flipped_iff {V T : Type*}
    (M : Mesh V T) (v : V → ℂ) (t : T) (ha : dz (M.faceDifferential v t) ≠ 0) :
    (edgeFrame (v ∘ M.corner t)).toLinearMap.det < 0 ↔
      1 < ‖coefficient (M.faceDifferential v t)‖ := by
  rw [M.det_target, ← det_neg_iff ha]
  constructor
  · intro h
    by_contra! hnonneg
    exact h.not_ge (mul_nonneg hnonneg (M.positive t).le)
  · exact fun h => mul_neg_of_neg_of_pos h (M.positive t)

/-- On a finite collection of positively oriented source faces, admissible visual coordinates
have a defined coefficient on every face and maximum coefficient norm strictly below one.
The maximum is taken as zero if there are no faces.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Eqs. (4)–(5); the explicit
denominator condition excludes the zero-denominator convention of complex division. -/
def Admissible {V T : Type*} [Fintype T] (M : Mesh V T) (v : V → ℂ) : Prop :=
  (∀ t, dz (M.faceDifferential v t) ≠ 0) ∧
    Finset.univ.sup (fun t => ‖coefficient (M.faceDifferential v t)‖₊) < 1

/-- For a finite mesh of positively oriented source faces, the strict, defined Beltrami
constraint is equivalent to every image triangle having strictly positive signed area.
This is a facewise statement, not global injectivity of the mesh map.

Hypotheses: the set of faces is finite and all source faces have positive signed area.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Eqs. (4)–(5) and Fig. 2. -/
theorem admissible_iff {V T : Type*} [Fintype T] (M : Mesh V T) (v : V → ℂ) :
    M.Admissible v ↔ ∀ t, 0 < (edgeFrame (v ∘ M.corner t)).toLinearMap.det := by
  simp only [Admissible, Finset.sup_lt_iff (show (⊥ : ℝ≥0) < 1 from zero_lt_one),
    Finset.mem_univ, forall_const]
  constructor
  · rintro ⟨ha, hμ⟩ t
    rw [M.det_target]
    exact mul_pos ((det_pos_iff _).2 ⟨ha t, hμ t⟩) (M.positive t)
  · intro h
    have hd (t : T) := h t
    have hc (t : T) : dz (M.faceDifferential v t) ≠ 0 ∧
        ‖coefficient (M.faceDifferential v t)‖ < 1 :=
      (det_pos_iff _).1 ((mul_pos_iff_of_pos_right (M.positive t)).1 (M.det_target v t ▸ hd t))
    exact ⟨fun t => (hc t).1, fun t => (hc t).2⟩

/-- The closed cortical triangle of a face is the convex hull of its three planar vertices.

Hypothesis: the source vertices are ordered with strictly positive signed area (`M.positive t`).

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Fig. 5A and S3 Text, Eq. (S1). -/
def face {V T : Type*} (M : Mesh V T) (t : T) : Set ℂ := convexHull ℝ (Set.range (M.u ∘ M.corner t))

/-- On a finite mesh, sum over face triangles the area integral of `w |f-data|² + s |∇f|²`
for the affine fit `f` determined by the proposed visual vertices `v`. Here `|∇f|²` is the
sum of squared norms along the two unit coordinate directions, `w` is a nonnegative confidence
weight, and `s` is strictly positive. Overlapping faces count with multiplicity. On a partition
the sum is the patch integral for the glued fit (`energy_eq_patchIntegral`). For measurable
data and weights each term is a nonnegative integral; otherwise `∫⁻` is the lower integral.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Eq. (4) and S3 Text. -/
def energy {V T : Type*}
    [Fintype T] (M : Mesh V T) (data : ℂ → ℂ) (w : ℂ → ℝ≥0) (s : {r : ℝ // 0 < r})
    (v : V → ℂ) : ℝ≥0∞ :=
  ∑ t : T, ∫⁻ z in M.face t,
    ENNReal.ofReal (w z * ‖M.faceMap v t z - data z‖ ^ 2 +
      s.val * (‖M.faceDifferential v t 1‖ ^ 2 + ‖M.faceDifferential v t I‖ ^ 2))

/-- The patch fit chooses an incident closed triangle and evaluates its affine extension,
returning zero off the union of the faces. Agreement on intersections makes the choice immaterial.

Hypothesis: `M` has positively oriented source triangles; there is no choice of a preferred face.

Sources: Derived here from the piecewise affine interpolation of Tu et al. (2021),
doi:10.1371/journal.pcbi.1009216, S3 Text, Eq. (S1). -/
def patchMap {V T : Type*} (M : Mesh V T) (v : V → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ t, z ∈ M.face t then M.faceMap v h.choose z else 0

/-- When the affine fits coincide on shared points, the patch fit agrees with the affine
extension on each entire closed triangle, including its edges and corners.

Hypotheses: all source faces have positive signed area and face values agree on intersections.

Sources: Derived here from Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, S3 Text. -/
theorem patchMap_eqOn {V T : Type*} (M : Mesh V T) (v : V → ℂ)
    (hcompat : ∀ i j, Set.EqOn (M.faceMap v i) (M.faceMap v j) (M.face i ∩ M.face j))
    (t : T) : Set.EqOn (M.patchMap v) (M.faceMap v t) (M.face t) := by
  intro z hz
  have h : ∃ i, z ∈ M.face i := ⟨t, hz⟩
  simpa [patchMap, h] using hcompat h.choose t ⟨h.choose_spec, hz⟩

/-- The mesh sum equals the area integral over the patch of the confidence-weighted squared
residual plus the Dirichlet density of the *single* fit `f`. The two coordinate derivatives
are taken from its real Fréchet derivative; their values on triangle boundaries do not matter.
For nonmeasurable inputs both sides use lower integrals, and infinity is permitted.

Hypotheses: finitely many positively oriented source triangles cover `P`; distinct closed
triangles intersect in sets of area zero; `f` agrees with the affine fit on every closed
triangle. Pairwise agreement on shared points supplies such an `f` by `patchMap_eqOn`.
Confidence weights are nonnegative and the smoothing parameter is strictly positive.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Eq. (4) and S3 Text, Eqs. (S1)–(S2);
the partition identity is derived here. -/
theorem energy_eq_patchIntegral {V T : Type*} [Fintype T] (M : Mesh V T) (data : ℂ → ℂ)
    (w : ℂ → ℝ≥0) (s : {r : ℝ // 0 < r}) (v : V → ℂ) (P : Set ℂ) (f : ℂ → ℂ)
    (hcover : P = ⋃ t, M.face t)
    (hdisj : Pairwise fun i j => AEDisjoint volume (M.face i) (M.face j))
    (hfit : ∀ t, Set.EqOn f (M.faceMap v t) (M.face t)) :
    M.energy data w s v = ∫⁻ z in P, ENNReal.ofReal ((w z : ℝ) * ‖f z - data z‖ ^ 2 +
      s.val * (‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z I‖ ^ 2)) := by
  have hc (t : T) : Convex ℝ (M.face t) := convex_convexHull _ _
  rw [energy, hcover, lintegral_iUnion₀ (fun t => (hc t).nullMeasurableSet volume) hdisj,
    tsum_fintype]
  apply Finset.sum_congr rfl
  intro t _
  apply setLIntegral_congr_fun_ae₀ ((hc t).nullMeasurableSet volume)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp ((hc t).addHaar_frontier volume)] with z hz
  intro hzt
  have hi : z ∈ interior (M.face t) := by
    by_contra hn
    exact hz ⟨subset_closure hzt, hn⟩
  have he : Filter.EventuallyEq (nhds z) f (M.faceMap v t) :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hi) (fun _ hy => hfit t hy)
  rw [hfit t hzt, he.fderiv_eq, M.fderiv_faceMap]

/-- A smoothed mesh map is an admissible choice of visual vertex coordinates of finite
energy, with energy no greater than that of any other admissible choice, for the given
visual data, nonnegative confidence and strictly positive smoothing weight. This specifies
the constrained argmin without asserting that the strict feasible set attains a minimum.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Eq. (4). -/
def IsSmoothing {V T : Type*} [Fintype T] (M : Mesh V T) (data : ℂ → ℂ) (w : ℂ → ℝ≥0)
    (s : {r : ℝ // 0 < r}) (v : V → ℂ) : Prop :=
  M.Admissible v ∧ M.energy data w s v ≠ ⊤ ∧
    ∀ v', M.Admissible v' → M.energy data w s v ≤ M.energy data w s v'

/-- For finite positively oriented source faces, any finite-energy constrained minimizer
for the specified visual data, nonnegative confidence and positive smoothing weight has
positive signed image area on every triangle.

Hypotheses: `M` has finitely many positively oriented faces and `v` is a constrained minimizer.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Eq. (4) and Fig. 2. -/
theorem IsSmoothing.no_flip {V T : Type*} [Fintype T] {M : Mesh V T} {data : ℂ → ℂ} {w : ℂ → ℝ≥0}
    {s : {r : ℝ // 0 < r}} {v : V → ℂ} (h : M.IsSmoothing data w s v) (t : T) :
    0 < (edgeFrame (v ∘ M.corner t)).toLinearMap.det := (M.admissible_iff v).1 h.1 t

end Mesh
end RetinotopicSmoothing
