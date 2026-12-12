/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Polygon.AreaPerimeter
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex model energy of an epithelial sheet

A fixed mesh records the cyclic vertex labels of its cells. Moving a vertex changes the
positions used by every incident cell. On a convex polygonal tiling the boundary lists are
counterclockwise; the same energy formula extends to arbitrary positions, using signed areas.
It does not assert that the cells tile the plane or that prescribed areas and perimeters
are attainable. Junction tensions can have either sign. It is the *shifted*, preferred-perimeter
energy that is always nonnegative.
-/

@[expose] public section

namespace EpithelialVertexModel

open scoped NNReal

/-- The connectivity of `n` cells on `v` labelled vertices: each cell specifies a cyclic
polygon with at least three corners. An epithelial realization uses counterclockwise convex
cells with matching shared sides; the connectivity alone does not impose geometric conditions.

Sources: Barton, Henkes, Weijer and Sknepnek, “Overview of the Vertex Model”,
https://doi.org/10.1371/journal.pcbi.1005569. -/
structure Mesh (n v : ℕ) where
  /-- Number of corners after the first three in each cell; triangles have zero extra corners.

Sources: Barton et al., polygonal cell boundaries in Eqs. (3)–(4),
https://doi.org/10.1371/journal.pcbi.1005569. -/
  extra : Fin n → ℕ
  /-- Cyclic list of `extra i + 3` vertex labels of cell `i`; different cells may share labels.

Sources: Barton et al., Eqs. (3)–(4), https://doi.org/10.1371/journal.pcbi.1005569. -/
  boundary : (i : Fin n) → Polygon (Fin v) (extra i + 3)

/-- A cell's reference area, strictly positive area modulus, and nonnegative perimeter modulus.
The algebraic energy accepts any real reference area.

Sources: Barton et al., Eq. (1), https://doi.org/10.1371/journal.pcbi.1005569. -/
structure Material where
  /-- The reference area $A_i^0$ in the area penalty, measured in units of area.

Sources: Barton et al., Eq. (1), https://doi.org/10.1371/journal.pcbi.1005569. -/
  referenceArea : ℝ
  /-- The real area modulus $K_i$, the weight before division by two.

Sources: Barton et al., Eq. (1), https://doi.org/10.1371/journal.pcbi.1005569. -/
  areaModulus : ℝ
  /-- The model assumes a strictly positive area modulus $K_i>0$.

Sources: Barton et al., area elasticity in Eq. (1), https://doi.org/10.1371/journal.pcbi.1005569. -/
  areaModulus_pos : 0 < areaModulus
  /-- The nonnegative perimeter modulus $Γ_i$, which may vanish.

Sources: Barton et al., Eq. (1), https://doi.org/10.1371/journal.pcbi.1005569. -/
  perimeterModulus : ℝ≥0

namespace Mesh

/-- A cell-side occurrence is a cell and one of its cyclic corner indices. It represents the
side from that corner to its successor, with the last index followed by zero.

Sources: Barton et al., Eqs. (3)–(4), https://doi.org/10.1371/journal.pcbi.1005569. -/
abbrev Side {n v : ℕ} (M : Mesh n v) := (i : Fin n) × Fin (M.extra i + 3)

/-- The polygon of cell `i` at positions `r` has vertices `r` evaluated on its cyclic labels.
Coordinates are complex numbers with the standard Euclidean metric and orientation.

Sources: Barton et al., Eqs. (3)–(4), https://doi.org/10.1371/journal.pcbi.1005569. -/
def cellPolygon {n v : ℕ} (M : Mesh n v) (r : Fin v → ℂ) (i : Fin n) :
    Polygon ℂ (M.extra i + 3) := ⟨fun j => r (M.boundary i j)⟩

/-- The junction of a side is the unordered pair of successive boundary labels. Oppositely
oriented occurrences in adjacent cells therefore give the same junction.

Sources: Barton et al., Eq. (1) and the paragraph following it,
https://doi.org/10.1371/journal.pcbi.1005569. -/
def junction {n v : ℕ} (M : Mesh n v) (s : M.Side) : Sym2 (Fin v) :=
  s(M.boundary s.1 s.2, M.boundary s.1 (finRotate _ s.2))

/-- The finite set of junctions is the image of all cell-side occurrences under the unordered
endpoint map. A shared junction appears once in this set.

Sources: Barton et al., Eq. (1), https://doi.org/10.1371/journal.pcbi.1005569. -/
def junctions {n v : ℕ} (M : Mesh n v) : Finset (Sym2 (Fin v)) := Finset.univ.image M.junction

attribute [local instance] Complex.finrank_real_complex_fact

/-- The positions `r` realize a face-to-face tiling of `region` by the mesh if each cyclic cell
has distinct corners, positive signed area, and all its vertices on the left of every directed
side (on the side line is allowed). Their closed convex hulls cover exactly `region`. Two
different cells meet in the empty set, one common labelled vertex, or one entire common
labelled side. This describes a finite tissue region without requiring a finite family of
bounded polygons to cover the whole plane.

Sources: Barton et al., “Overview of the Vertex Model”, polygonal partition before Eq. (1),
https://doi.org/10.1371/journal.pcbi.1005569. -/
def IsTilingOf {n v : ℕ} (M : Mesh n v) (r : Fin v → ℂ) (region : Set ℂ) : Prop :=
  let p := M.cellPolygon r
  let hull := fun i => convexHull ℝ (Set.range (p i).vertices)
  (∀ i, Function.Injective (p i).vertices ∧ 0 < (p i).shoelaceArea ∧
    ∀ j k, 0 ≤ Complex.orientation.areaForm (p i (finRotate _ j) - p i j) (p i k - p i j)) ∧
  (⋃ i, hull i) = region ∧
  ∀ i j, i ≠ j → hull i ∩ hull j = ∅ ∨
    (∃ a b, M.boundary i a = M.boundary j b ∧ hull i ∩ hull j = {p i a}) ∨
    ∃ a b, M.junction ⟨i, a⟩ = M.junction ⟨j, b⟩ ∧ hull i ∩ hull j = (p i).edgeSet ℝ a

end Mesh

/-- The length of an unordered junction with endpoints `u` and `w` is the Euclidean distance
between their positions `r u` and `r w`, independent of endpoint order.

Sources: Barton et al., Eqs. (1), (4), https://doi.org/10.1371/journal.pcbi.1005569. -/
noncomputable def junctionLength {v : ℕ} (r : Fin v → ℂ) : Sym2 (Fin v) → ℝ :=
  Sym2.lift ⟨fun a b => dist (r a) (r b), fun _ _ => dist_comm _ _⟩

namespace Mesh

/-- For cyclic cells with positions `r`, positive area moduli, nonnegative perimeter moduli,
and real junction tensions, the vertex energy sums $K_i(A_i-A_i^0)^2/2+Γ_i P_i^2/2$
over cells and adds twice the sum of tension times Euclidean length over distinct junctions.
$A_i$ is the signed shoelace area (ordinary area for counterclockwise convex cells), and $P_i$
includes the closing side. Negative tension is allowed.

Sources: Barton, Henkes, Weijer and Sknepnek, PLoS Comput. Biol. 13 (2017), e1005569,
Eqs. (1), (3)–(4), https://doi.org/10.1371/journal.pcbi.1005569. -/
noncomputable def energy {n v : ℕ} (M : Mesh n v) (m : Fin n → Material)
    (tension : Sym2 (Fin v) → ℝ) (r : Fin v → ℂ) : ℝ :=
  (∑ i, ((m i).areaModulus / 2 * ((M.cellPolygon r i).shoelaceArea - (m i).referenceArea) ^ 2 +
    ((m i).perimeterModulus : ℝ) / 2 * (M.cellPolygon r i).cyclicPerimeter ^ 2)) +
    2 * ∑ e ∈ M.junctions, tension e * junctionLength r e

/-- The preferred-perimeter energy is the sum over cells of $K_i(A_i-A_i^0)^2/2$ and
$Γ_i(P_i-P_i^0)^2/2$, with positive area moduli, nonnegative perimeter moduli and prescribed
target perimeters `p₀`. It contains no separate junction term.

Sources: Barton et al., paragraph after Eq. (1) and the homogeneous specialization Eq. (20),
https://doi.org/10.1371/journal.pcbi.1005569. -/
noncomputable def preferredEnergy {n v : ℕ} (M : Mesh n v) (m : Fin n → Material)
    (p₀ : Fin n → ℝ) (r : Fin v → ℂ) : ℝ :=
  ∑ i, ((m i).areaModulus / 2 * ((M.cellPolygon r i).shoelaceArea - (m i).referenceArea) ^ 2 +
    ((m i).perimeterModulus : ℝ) / 2 * ((M.cellPolygon r i).cyclicPerimeter - p₀ i) ^ 2)

/-- If every junction in the mesh has nonnegative tension, the vertex energy is nonnegative
at every position, with positive area moduli and nonnegative perimeter moduli.

Sources: Derived here from Barton et al., Eq. (1), https://doi.org/10.1371/journal.pcbi.1005569. -/
theorem energy_nonneg {n v : ℕ} (M : Mesh n v) (m : Fin n → Material)
    (tension : Sym2 (Fin v) → ℝ) (r : Fin v → ℂ) (ht : ∀ e ∈ M.junctions, 0 ≤ tension e) :
    0 ≤ M.energy m tension r := by
  unfold energy
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro i _
    have := (m i).areaModulus_pos
    positivity
  · apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro e he
    apply mul_nonneg (ht e he)
    refine Sym2.inductionOn e (fun a b => ?_)
    change 0 ≤ dist (r a) (r b)
    exact dist_nonneg

/-- For arbitrary real target perimeters and positions, positive area moduli and nonnegative
perimeter moduli give nonnegative preferred-perimeter energy, without any tension hypothesis.

Sources: Derived here from Barton et al., preferred-perimeter form following Eq. (1),
https://doi.org/10.1371/journal.pcbi.1005569. -/
theorem preferredEnergy_nonneg {n v : ℕ} (M : Mesh n v) (m : Fin n → Material)
    (p₀ : Fin n → ℝ) (r : Fin v → ℂ) : 0 ≤ M.preferredEnergy m p₀ r := by
  unfold preferredEnergy
  apply Finset.sum_nonneg
  intro i _
  have := (m i).areaModulus_pos
  positivity

/-- Preferred energy is zero exactly when every cell attains its reference area and every cell
with nonzero perimeter modulus attains its target perimeter. Area moduli are strictly positive;
a zero perimeter modulus puts no constraint on that cell's perimeter.

Sources: Derived here from Barton et al., preferred-perimeter form following Eq. (1),
https://doi.org/10.1371/journal.pcbi.1005569. -/
theorem preferredEnergy_eq_zero_iff {n v : ℕ} (M : Mesh n v) (m : Fin n → Material)
    (p₀ : Fin n → ℝ) (r : Fin v → ℂ) : M.preferredEnergy m p₀ r = 0 ↔
      ∀ i, (M.cellPolygon r i).shoelaceArea = (m i).referenceArea ∧
        ((m i).perimeterModulus = 0 ∨ (M.cellPolygon r i).cyclicPerimeter = p₀ i) := by
  unfold preferredEnergy
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by have := (m i).areaModulus_pos; positivity)]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro i
  have hk := (m i).areaModulus_pos
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp [div_eq_mul_inv, mul_eq_zero, hk.ne', sub_eq_zero]

/-- A configuration which realizes all reference areas and all target perimeters with positive
modulus is a global minimizer of the preferred energy over all vertex positions. This does not
assert such a configuration exists. Area moduli are positive and perimeter moduli nonnegative.

Sources: Derived here from Barton et al., discussion of compatibility after Eq. (20),
https://doi.org/10.1371/journal.pcbi.1005569. -/
theorem isMinOn_preferredEnergy_of_targets {n v : ℕ} (M : Mesh n v) (m : Fin n → Material)
    (p₀ : Fin n → ℝ) (r : Fin v → ℂ)
    (hA : ∀ i, (M.cellPolygon r i).shoelaceArea = (m i).referenceArea)
    (hP : ∀ i, (m i).perimeterModulus ≠ 0 → (M.cellPolygon r i).cyclicPerimeter = p₀ i) :
    IsMinOn (M.preferredEnergy m p₀) Set.univ r := by
  have hz := (M.preferredEnergy_eq_zero_iff m p₀ r).2 fun i => ⟨hA i, or_iff_not_imp_left.2 (hP i)⟩
  exact isMinOn_univ_iff.2 fun x => by rw [hz]; exact M.preferredEnergy_nonneg m p₀ x

/-- When each distinct junction occurs exactly twice among the cell sides, and the tension on
every side of cell `i` is $-Γ_iP_i^0$, the vertex energy equals the preferred energy minus
$\sum_i Γ_i(P_i^0)^2/2$, independently of the vertex positions. The counting hypothesis is
needed at a free boundary. Area moduli are positive and perimeter moduli nonnegative.

Sources: Barton et al., Eq. (1) and the following square completion,
https://doi.org/10.1371/journal.pcbi.1005569; the incidence count is proved explicitly here. -/
theorem energy_eq_preferredEnergy_sub {n v : ℕ} (M : Mesh n v) (m : Fin n → Material)
    (tension : Sym2 (Fin v) → ℝ) (p₀ : Fin n → ℝ) (r : Fin v → ℂ)
    (htwo : ∀ e ∈ M.junctions, (Finset.univ.filter fun s : M.Side => M.junction s = e).card = 2)
    (ht : ∀ i j, tension (M.junction ⟨i, j⟩) = -((m i).perimeterModulus : ℝ) * p₀ i) :
    M.energy m tension r = M.preferredEnergy m p₀ r -
      ∑ i, ((m i).perimeterModulus : ℝ) / 2 * (p₀ i) ^ 2 := by
  have hcount (f : Sym2 (Fin v) → ℝ) : (∑ s : M.Side, f (M.junction s)) =
      2 * ∑ e ∈ M.junctions, f e := by
    rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := M.junctions) (g := M.junction)
      (fun _ h => Finset.mem_image_of_mem _ h) f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he => by simp [htwo e he, nsmul_eq_mul]
  have hline : 2 * ∑ e ∈ M.junctions, tension e * junctionLength r e =
      ∑ i, (-((m i).perimeterModulus : ℝ) * p₀ i) * (M.cellPolygon r i).cyclicPerimeter := by
    rw [← hcount (fun e => tension e * junctionLength r e), Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polygon.cyclicPerimeter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [ht]; rfl
  unfold energy preferredEnergy
  rw [hline, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- With positive friction `γ`, a vertex trajectory is overdamped if at every time and vertex
its velocity exists and the partial real gradient of the vertex energy is minus `γ` times
that velocity. The partial gradient varies only this vertex and fixes all others.
Area moduli are positive, perimeter moduli nonnegative, and tensions may have either sign.

Sources: Barton et al., Eq. (2) with the force from Eq. (1),
https://doi.org/10.1371/journal.pcbi.1005569. -/
def IsOverdamped {n v : ℕ} (M : Mesh n v) (m : Fin n → Material)
    (tension : Sym2 (Fin v) → ℝ) (γ : ℝ) (r : ℝ → Fin v → ℂ) : Prop :=
  0 < γ ∧ ∀ t u, ∃ velocity : ℂ, HasDerivAt (fun s => r s u) velocity t ∧
    HasGradientAt (fun z => M.energy m tension (Function.update (r t) u z))
      (-(γ • velocity)) (r t u)

end Mesh

/-- The dimensionless target shape index is $P₀/\sqrt{A₀}$ for a strictly positive reference
area `A₀` and real target perimeter `P₀`. The positive-area subtype excludes a zero denominator.

Sources: Barton et al., “Activity driven fluidisation phase diagram”, after Eq. (20),
https://doi.org/10.1371/journal.pcbi.1005569. -/
noncomputable def shapeIndex (A₀ : {a : ℝ // 0 < a}) (P₀ : ℝ) : ℝ := P₀ / Real.sqrt A₀.val

/-- Changing the length unit by a positive factor `c` sends positive reference area `A₀` to
`c² A₀` and real target perimeter `P₀` to `c P₀` without changing the target shape index.

Sources: Derived here from the shape factor following Barton et al., Eq. (20),
https://doi.org/10.1371/journal.pcbi.1005569. -/
theorem shapeIndex_scale {c : ℝ} (hc : 0 < c) (A₀ : {a : ℝ // 0 < a}) (P₀ : ℝ) :
    shapeIndex ⟨c ^ 2 * A₀.val, mul_pos (sq_pos_of_pos hc) A₀.property⟩ (c * P₀) =
      shapeIndex A₀ P₀ := by
  simp only [shapeIndex, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  exact mul_div_mul_left _ _ hc.ne'

end EpithelialVertexModel
