/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Polygon.Basic
import Mathlib.Tactic.Ring

/-!
# Area and perimeter of a cyclic polygon

The last vertex is followed by the first. The perimeter uses only distances; for the signed
shoelace area we use the standard orientation of the complex plane.
-/

@[expose] public section

namespace Polygon

attribute [local instance] Complex.finrank_real_complex_fact

/-- The cyclic perimeter of a polygon in a pseudometric space is the sum of distances between
successive vertices, including the closing edge. The empty sum is zero.

Sources: Barton, Henkes, Weijer and Sknepnek, PLoS Comput. Biol. 13 (2017), e1005569,
Eq. (4), https://doi.org/10.1371/journal.pcbi.1005569; extended here to pseudometric spaces. -/
noncomputable def cyclicPerimeter {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (p : Polygon P n) : ℝ := ∑ j, dist (p j) (p (finRotate n j))

/-- For a polygon in the complex plane, the signed shoelace area is half the cyclic sum of
$x_j y_{j+1}-y_j x_{j+1}$. It gives ordinary area on counterclockwise simple polygons;
the formula uses the signed sum without imposing simplicity or an orientation on the input.

Sources: Barton, Henkes, Weijer and Sknepnek, PLoS Comput. Biol. 13 (2017), e1005569,
Eq. (3), https://doi.org/10.1371/journal.pcbi.1005569. -/
noncomputable def shoelaceArea {n : ℕ} (p : Polygon ℂ n) : ℝ :=
  (∑ j, Complex.orientation.areaForm (p j) (p (finRotate n j))) / 2

/-- Scaling every vertex of a polygon in a real normed space by a real scalar multiplies the
cyclic perimeter by the scalar's absolute value, including at scale zero.

Sources: Derived here from the cyclic perimeter formula of Barton, Henkes, Weijer and Sknepnek,
Eq. (4), https://doi.org/10.1371/journal.pcbi.1005569. -/
theorem cyclicPerimeter_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (p : Polygon E n) (c : ℝ) :
    cyclicPerimeter (⟨fun j => c • p j⟩ : Polygon E n) = |c| * p.cyclicPerimeter := by
  change (∑ j, dist (c • p j) (c • p (finRotate n j))) = _
  simp only [cyclicPerimeter, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    Finset.mul_sum]

/-- Scaling every vertex of a polygon in the complex plane by a real scalar multiplies its
signed shoelace area by the square of the scalar. No nondegeneracy is required.

Sources: Derived here from the planar area formula of Barton, Henkes, Weijer and Sknepnek,
Eq. (3), https://doi.org/10.1371/journal.pcbi.1005569. -/
theorem shoelaceArea_smul {n : ℕ} (p : Polygon ℂ n) (c : ℝ) :
    shoelaceArea (⟨fun j => c • p j⟩ : Polygon ℂ n) = c ^ 2 * p.shoelaceArea := by
  change (∑ j, Complex.orientation.areaForm (c • p j) (c • p (finRotate n j))) / 2 = _
  simp only [shoelaceArea, map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

end Polygon
