/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Analysis.InnerProductSpace.TwoDim

/-!
# The Simson–Wallace theorem

The feet of the perpendiculars from a point of a Euclidean plane to the three side lines of
an affinely independent triangle are collinear exactly when the point lies on its circumcircle.
The proof uses the affine line projection formula and a factorization of the signed area of the
pedal triangle. The feet need not be pairwise distinct, but are never all equal. At the
first vertex their span is its altitude; at its antipode the span is the opposite side.

## References

* R. A. Johnson, *Modern Geometry* (1929), §§192–193, pp. 137–138.
* K. S. Kedlaya, *Geometry Unbound* (2006), Theorem 6.4.1.
-/

public section

noncomputable section

open scoped Affine RealInnerProductSpace
open EuclideanGeometry

namespace Affine.Simplex

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem projection_line_eq (a b p : P) :
    (orthogonalProjection (line[ℝ, a, b]) p : P) =
      (⟪(b -ᵥ a : V), (p -ᵥ a : V)⟫ / ‖(b -ᵥ a : V)‖ ^ 2) • (b -ᵥ a : V) +ᵥ a := by
  let u : V := b -ᵥ a
  let t : ℝ := ⟪u, p -ᵥ a⟫ / ‖u‖ ^ 2
  change (orthogonalProjection (line[ℝ, a, b]) p : P) = t • u +ᵥ a
  apply (coe_orthogonalProjection_eq_iff_mem (s := line[ℝ, a, b])).2
  refine ⟨?_, ?_⟩
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨t, by rw [AffineMap.lineMap_apply]⟩
  · rw [direction_affineSpan, vectorSpan_pair_rev,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪u, p -ᵥ (t • u +ᵥ a)⟫ = 0
    rw [vsub_vadd_eq_vsub_sub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases hu : u = 0
    · simp [hu]
    · dsimp only [t]
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)), sub_self]

private theorem orthogonalProjectionSpan_faceOpposite_eq_line (s : Triangle ℝ P)
    (p : P) (i j k : Fin 3) (h : ({i} : Set (Fin 3))ᶜ = {j, k}) :
    ((s.faceOpposite i).orthogonalProjectionSpan p : P) =
      (orthogonalProjection (line[ℝ, s.points j, s.points k]) p : P) := by
  unfold orthogonalProjectionSpan
  refine orthogonalProjection_congr ?_ rfl
  rw [range_faceOpposite_points, h, Set.image_pair]

private theorem pedal_determinant {m n k x y : ℝ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hL : m + n - 2 * k ≠ 0) :
    let α := (m * x + k * y) / m
    let β := (k * x + n * y) / n
    let ζ := ((k - m) * (x - 1) + (n - k) * y) / (m + n - 2 * k)
    α * β - β + ζ * (β - α) =
      (m * n - k ^ 2) / (m * n * (m + n - 2 * k)) *
        (m * x ^ 2 + 2 * k * x * y + n * y ^ 2 - m * x - n * y) := by
  dsimp only
  generalize h : m + n - 2 * k = L at hL ⊢
  field_simp [hm, hn, hL]
  rw [← h]
  ring

section

variable [Fact (Module.finrank ℝ V = 2)]

private theorem exists_smul_of_areaForm_zero (ρ : Orientation ℝ V (Fin 2)) {u v : V}
    (hu : u ≠ 0) (hz : ρ.areaForm u v = 0) : ∃ r : ℝ, r • u = v := by
  by_cases h : 0 ≤ ⟪u, v⟫
  · obtain ⟨r, _, hr⟩ :=
      ((ρ.nonneg_inner_and_areaForm_eq_zero_iff_sameRay u v).mp ⟨h, hz⟩).exists_nonneg_left hu
    exact ⟨r, hr⟩
  · have hv : 0 ≤ ⟪u, -v⟫ := by rw [inner_neg_right]; exact neg_nonneg.mpr (le_of_not_ge h)
    have hz' : ρ.areaForm u (-v) = 0 := by rw [map_neg, hz, neg_zero]
    obtain ⟨r, _, hr⟩ :=
      ((ρ.nonneg_inner_and_areaForm_eq_zero_iff_sameRay u (-v)).mp
        ⟨hv, hz'⟩).exists_nonneg_left hu
    exact ⟨-r, by rw [neg_smul, hr, neg_neg]⟩

private theorem collinear_iff_areaForm_vsub_eq_zero (ρ : Orientation ℝ V (Fin 2)) (a b c : P) :
    Collinear ℝ ({a, b, c} : Set P) ↔ ρ.areaForm (b -ᵥ a : V) (c -ᵥ a : V) = 0 := by
  by_cases h : b = a
  · subst b
    simp [collinear_pair]
  rw [collinear_iff_of_mem (Set.mem_insert a _)]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨r, hr⟩ := hu b (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    obtain ⟨t, ht⟩ := hu c (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    suffices (b -ᵥ a : V) = r • u ∧ (c -ᵥ a : V) = t • u by
      rw [this.1, this.2]
      simp [map_smul, LinearMap.smul_apply]
    exact ⟨by rw [hr, vadd_vsub], by rw [ht, vadd_vsub]⟩
  · intro hz
    obtain ⟨r, hr⟩ := exists_smul_of_areaForm_zero ρ (vsub_ne_zero.mpr h) hz
    refine ⟨b -ᵥ a, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨r, by rw [hr, vsub_vadd]⟩

private theorem exists_pair_coeffs (ρ : Orientation ℝ V (Fin 2)) {u v : V}
    (hu : u ≠ 0) (h : ρ.areaForm u v ≠ 0) (q : V) : ∃ x y : ℝ, q = x • u + y • v := by
  let x := ρ.areaForm q v / ρ.areaForm u v
  let y := ρ.areaForm u q / ρ.areaForm u v
  let z := q - (x • u + y • v)
  have h₁ : ρ.areaForm u z = 0 := by
    simp only [z, map_sub, map_add, map_smul, smul_eq_mul, Orientation.areaForm_apply_self,
      mul_zero, zero_add, y, div_mul_cancel₀ _ h, sub_self]
  have h₂ : ρ.areaForm z v = 0 := by
    simp only [z, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, Orientation.areaForm_apply_self, mul_zero, add_zero,
      x, div_mul_cancel₀ _ h, sub_self]
  obtain ⟨r, hr⟩ := exists_smul_of_areaForm_zero ρ hu h₁
  rw [← hr, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at h₂
  have hz : z = 0 := by rw [← hr, h₂.resolve_right h, zero_smul]
  exact ⟨x, y, sub_eq_zero.mp hz⟩

/-- **Simson–Wallace theorem.** For a nondegenerate triangle in a two-dimensional real
Euclidean affine space, the three orthogonal projections of a point to the side lines are
collinear if and only if the point belongs to the triangle's circumcircle. The feet need not
be distinct. -/
private theorem collinear_orthogonalProjectionSpan_faceOpposite_iff_mem_circumsphere
    (s : Triangle ℝ P) (p : P) :
    Collinear ℝ ({((s.faceOpposite 2).orthogonalProjectionSpan p : P),
      ((s.faceOpposite 1).orthogonalProjectionSpan p : P),
      ((s.faceOpposite 0).orthogonalProjectionSpan p : P)} : Set P) ↔ p ∈ s.circumsphere := by
  have hf : Module.finrank ℝ V = 2 := Fact.out
  let _ : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ hf
  let ρ : Orientation ℝ V (Fin 2) := (Module.finBasisOfFinrankEq ℝ V hf).orientation
  let a := s.points 0
  let b := s.points 1
  let c := s.points 2
  let u : V := b -ᵥ a
  let v : V := c -ᵥ a
  let q : V := p -ᵥ a
  let m := ‖u‖ ^ 2
  let n := ‖v‖ ^ 2
  let k := ⟪u, v⟫
  have hba : b ≠ a := s.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hca : c ≠ a := s.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hcb : c ≠ b := s.independent.injective.ne (by decide : (2 : Fin 3) ≠ 1)
  have hu : u ≠ 0 := vsub_ne_zero.mpr hba
  have hv : v ≠ 0 := vsub_ne_zero.mpr hca
  have huv : ρ.areaForm u v ≠ 0 := by
    have h := (affineIndependent_iff_not_collinear_of_ne (k := ℝ) (p := s.points)
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2)).mp s.independent
    exact fun hz ↦ h ((collinear_iff_areaForm_vsub_eq_zero ρ a b c).mpr hz)
  obtain ⟨x, y, hq⟩ := exists_pair_coeffs ρ hu huv q
  have hm : m ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hn : n ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have huv' : ⟪v, u⟫ = k := real_inner_comm u v
  have hvu : (c -ᵥ b : V) = v - u := by
    dsimp [u, v]
    rw [sub_eq_add_neg, neg_vsub_eq_vsub_rev, vsub_add_vsub_cancel]
  have hL : ‖(c -ᵥ b : V)‖ ^ 2 = m + n - 2 * k := by
    rw [hvu, norm_sub_sq_real, huv']
    dsimp [m, n]
    ring
  have hL₀ : m + n - 2 * k ≠ 0 := hL ▸ pow_ne_zero 2
    (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hcb))
  have hGram : m * n - k ^ 2 = (ρ.areaForm u v) ^ 2 := by
    have h := ρ.inner_sq_add_areaForm_sq u v
    dsimp only [m, n, k]
    linarith
  have hGram₀ : m * n - k ^ 2 ≠ 0 := by rw [hGram]; exact pow_ne_zero 2 huv
  have hU : ⟪u, q⟫ = m * x + k * y := by
    rw [hq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    dsimp only [m, k]
    ring
  have hV : ⟪v, q⟫ = k * x + n * y := by
    rw [hq, inner_add_right, real_inner_smul_right, real_inner_smul_right, huv',
      real_inner_self_eq_norm_sq]
    dsimp only [n]
    ring
  have hqb : (p -ᵥ b : V) = q - u := by
    dsimp [q, u]
    rw [sub_eq_add_neg, neg_vsub_eq_vsub_rev, vsub_add_vsub_cancel]
  have hUV : ⟪(c -ᵥ b : V), (p -ᵥ b : V)⟫ = (k - m) * (x - 1) + (n - k) * y := by
    rw [hvu, hqb, inner_sub_left, inner_sub_right, inner_sub_right, hV, hU, huv',
      real_inner_self_eq_norm_sq]
    dsimp only [m, k]
    ring
  let α := (m * x + k * y) / m
  let β := (k * x + n * y) / n
  let ζ := ((k - m) * (x - 1) + (n - k) * y) / (m + n - 2 * k)
  let X : P := (s.faceOpposite 0).orthogonalProjectionSpan p
  let Y : P := (s.faceOpposite 1).orthogonalProjectionSpan p
  let Z : P := (s.faceOpposite 2).orthogonalProjectionSpan p
  have hZ : Z = α • u +ᵥ a := by
    rw [show Z = _ from orthogonalProjectionSpan_faceOpposite_eq_line s p 2 0 1
      (by ext i; fin_cases i <;> decide)]
    rw [projection_line_eq, show (b -ᵥ a : V) = u from rfl, show (p -ᵥ a : V) = q from rfl, hU]
  have hY : Y = β • v +ᵥ a := by
    rw [show Y = _ from orthogonalProjectionSpan_faceOpposite_eq_line s p 1 0 2
      (by ext i; fin_cases i <;> decide)]
    rw [projection_line_eq, show (c -ᵥ a : V) = v from rfl, show (p -ᵥ a : V) = q from rfl, hV]
  have hX : X = ζ • (v - u) +ᵥ b := by
    rw [show X = _ from orthogonalProjectionSpan_faceOpposite_eq_line s p 0 1 2
      (by ext i; fin_cases i <;> decide)]
    rw [projection_line_eq, hUV, hL, hvu]
  have hx : (X -ᵥ Z : V) = (1 - ζ - α) • u + ζ • v := by
    rw [hX, hZ, show b = u +ᵥ a from (vsub_vadd b a).symm, vadd_vadd,
      vadd_vsub_vadd_cancel_right, smul_sub, sub_smul, sub_smul, one_smul]
    abel
  have hy : (Y -ᵥ Z : V) = (-α) • u + β • v := by
    rw [hY, hZ, vadd_vsub_vadd_cancel_right, neg_smul]
    abel
  have harea : ρ.areaForm (Y -ᵥ Z : V) (X -ᵥ Z : V) =
      (α * β - β + ζ * (β - α)) * ρ.areaForm u v := by
    rw [hy, hx]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Orientation.areaForm_apply_self, ρ.areaForm_swap v u]
    ring
  let o : V := s.circumcenter -ᵥ a
  have hdist (t : P) : dist t s.circumcenter ^ 2 =
      ‖(t -ᵥ a : V)‖ ^ 2 + ‖o‖ ^ 2 - 2 * ⟪(t -ᵥ a : V), o⟫ := by
    have ht : (t -ᵥ s.circumcenter : V) = (t -ᵥ a : V) - o := by
      dsimp [o]
      rw [sub_eq_add_neg, neg_vsub_eq_vsub_rev, vsub_add_vsub_cancel]
    rw [dist_eq_norm_vsub V t s.circumcenter, ht, norm_sub_sq_real]
    ring
  have ha : dist a s.circumcenter ^ 2 = ‖o‖ ^ 2 := by rw [hdist]; simp
  have hR : s.circumradius ^ 2 = ‖o‖ ^ 2 := by
    rw [← s.dist_circumcenter_eq_circumradius (i := 0)]
    exact ha
  have hO₁ : 2 * ⟪u, o⟫ = m := by
    have hb : dist b s.circumcenter ^ 2 = s.circumradius ^ 2 :=
      congrArg (· ^ 2) (s.dist_circumcenter_eq_circumradius 1)
    rw [hdist, hR] at hb
    change m + ‖o‖ ^ 2 - 2 * ⟪u, o⟫ = ‖o‖ ^ 2 at hb
    linarith
  have hO₂ : 2 * ⟪v, o⟫ = n := by
    have hc : dist c s.circumcenter ^ 2 = s.circumradius ^ 2 :=
      congrArg (· ^ 2) (s.dist_circumcenter_eq_circumradius 2)
    rw [hdist, hR] at hc
    change n + ‖o‖ ^ 2 - 2 * ⟪v, o⟫ = ‖o‖ ^ 2 at hc
    linarith
  have hqNorm : ‖q‖ ^ 2 = m * x ^ 2 + 2 * k * x * y + n * y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hq, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, ← hq, hU, hV]
    ring
  have hqO : 2 * ⟪q, o⟫ = m * x + n * y := by
    rw [hq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc
      _ = x * (2 * ⟪u, o⟫) + y * (2 * ⟪v, o⟫) := by ring
      _ = _ := by rw [hO₁, hO₂]; ring
  have hpower : dist p s.circumcenter ^ 2 - s.circumradius ^ 2 =
      m * x ^ 2 + 2 * k * x * y + n * y ^ 2 - m * x - n * y := by
    rw [hdist, hR, show (p -ᵥ a : V) = q from rfl, hqNorm, hqO]
    ring
  have hdet : α * β - β + ζ * (β - α) =
      ((m * n - k ^ 2) / (m * n * (m + n - 2 * k))) *
        (dist p s.circumcenter ^ 2 - s.circumradius ^ 2) := by
    rw [hpower]
    exact pedal_determinant hm hn hL₀
  have hfactor : (m * n - k ^ 2) / (m * n * (m + n - 2 * k)) ≠ 0 :=
    div_ne_zero hGram₀ (mul_ne_zero (mul_ne_zero hm hn) hL₀)
  change Collinear ℝ ({Z, Y, X} : Set P) ↔ p ∈ s.circumsphere
  rw [collinear_iff_areaForm_vsub_eq_zero ρ Z Y X, harea, hdet, mul_eq_zero,
    or_iff_left huv, mul_eq_zero, or_iff_right hfactor, sub_eq_zero, mem_sphere,
    circumsphere_center, circumsphere_radius]
  exact sq_eq_sq₀ dist_nonneg s.circumradius_nonneg

end

private theorem orthogonalProjection_line_eq_right_of_isDiameter {a b p : P}
    {s : Sphere P} (hp : s.IsDiameter a p) (hb : b ∈ s) :
    (orthogonalProjection line[ℝ, a, b] p : P) = b := by
  apply coe_orthogonalProjection_eq_iff_mem.mpr
  refine ⟨right_mem_affineSpan_pair ℝ a b, ?_⟩
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_orthogonal_singleton_iff_inner_right]
  apply (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr
  exact (Sphere.angle_eq_pi_div_two_iff_mem_sphere_of_isDiameter hp).mpr hb

private theorem span_eq_line_of_collinear_nontrivial {t : Set P}
    (h : Collinear ℝ t) (hn : t.Nontrivial) :
    ∃ x y : P, x ≠ y ∧ affineSpan ℝ t = line[ℝ, x, y] := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  refine ⟨x, y, hxy, le_antisymm (affineSpan_le.mpr ?_) (affineSpan_mono _ ?_)⟩
  · exact fun z hz ↦ h.mem_affineSpan_of_mem_of_ne hx hy hz hxy
  · exact Set.pair_subset hx hy

private theorem three_feet_nontrivial {a b c p : P} (h : ¬ Collinear ℝ ({a, b, c} : Set P)) :
    ({(orthogonalProjection line[ℝ, a, b] p : P),
      (orthogonalProjection line[ℝ, a, c] p : P),
      (orthogonalProjection line[ℝ, b, c] p : P)} : Set P).Nontrivial := by
  let x : P := orthogonalProjection line[ℝ, a, b] p
  let y : P := orthogonalProjection line[ℝ, a, c] p
  let z : P := orthogonalProjection line[ℝ, b, c] p
  change ({x, y, z} : Set P).Nontrivial
  rcases eq_or_ne x y with hxy | hxy
  · rcases eq_or_ne x z with hxz | hxz
    · have hx₁ : x ∈ line[ℝ, a, b] := orthogonalProjection_mem _
      have hx₂ : x ∈ line[ℝ, a, c] := by
        rw [hxy]
        exact orthogonalProjection_mem _
      have hx₃ : x ∈ line[ℝ, b, c] := by
        rw [hxz]
        exact orthogonalProjection_mem _
      have ha₁ := left_mem_affineSpan_pair ℝ a b
      have ha₂ := left_mem_affineSpan_pair ℝ a c
      exfalso
      rcases eq_or_ne x a with hxa | hxa
      · exact h (collinear_triple_of_mem_affineSpan_pair (hxa ▸ hx₃)
          (left_mem_affineSpan_pair ℝ b c) (right_mem_affineSpan_pair ℝ b c))
      · have hab := affineSpan_pair_eq_of_mem_of_mem_of_ne ha₁ hx₁ hxa.symm
        have hac := affineSpan_pair_eq_of_mem_of_mem_of_ne ha₂ hx₂ hxa.symm
        have hc : c ∈ line[ℝ, a, b] := (hac.symm.trans hab) ▸ right_mem_affineSpan_pair ℝ a c
        exact h (collinear_triple_of_mem_affineSpan_pair ha₁ (right_mem_affineSpan_pair ℝ a b) hc)
    · exact ⟨x, by simp, z, by simp, hxz⟩
  · exact ⟨x, by simp, y, by simp, hxy⟩

variable [Fact (Module.finrank ℝ V = 2)] in
/-- **Simson–Wallace theorem.** In a two-dimensional real Euclidean affine space, the feet
of a point on the three side lines of a nondegenerate triangle are collinear exactly on
the circumcircle. The feet are never all equal, so in the collinear case their affine
span is a line. At vertex `0` this is the altitude from that vertex; at its antipode on
the circumcircle it is the opposite side line. -/
theorem simson_wallace (s : Triangle ℝ P) :
    let feet (p : P) : Set P :=
      {((s.faceOpposite 2).orthogonalProjectionSpan p : P),
       ((s.faceOpposite 1).orthogonalProjectionSpan p : P),
       ((s.faceOpposite 0).orthogonalProjectionSpan p : P)}
    (∀ p, Collinear ℝ (feet p) ↔ p ∈ s.circumsphere) ∧
      (∀ p, (feet p).Nontrivial) ∧
      (∀ p ∈ s.circumsphere, ∃ x y : P, x ≠ y ∧ affineSpan ℝ (feet p) = line[ℝ, x, y]) ∧
      affineSpan ℝ (feet (s.points 0)) = s.altitude 0 ∧
      ∀ p : P, s.circumsphere.IsDiameter (s.points 0) p →
        affineSpan ℝ (feet p) = line[ℝ, s.points 1, s.points 2] := by
  dsimp only
  let a := s.points 0
  let b := s.points 1
  let c := s.points 2
  have h2 (p : P) : ((s.faceOpposite 2).orthogonalProjectionSpan p : P) =
      (orthogonalProjection line[ℝ, a, b] p : P) :=
    orthogonalProjectionSpan_faceOpposite_eq_line s p 2 0 1 (by ext i; fin_cases i <;> decide)
  have h1 (p : P) : ((s.faceOpposite 1).orthogonalProjectionSpan p : P) =
      (orthogonalProjection line[ℝ, a, c] p : P) :=
    orthogonalProjectionSpan_faceOpposite_eq_line s p 1 0 2 (by ext i; fin_cases i <;> decide)
  have h0 (p : P) : ((s.faceOpposite 0).orthogonalProjectionSpan p : P) =
      (orthogonalProjection line[ℝ, b, c] p : P) :=
    orthogonalProjectionSpan_faceOpposite_eq_line s p 0 1 2 (by ext i; fin_cases i <;> decide)
  have hnc : ¬ Collinear ℝ ({a, b, c} : Set P) :=
    (affineIndependent_iff_not_collinear_of_ne (k := ℝ) (p := s.points)
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2)).mp s.independent
  refine ⟨collinear_orthogonalProjectionSpan_faceOpposite_iff_mem_circumsphere s, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [h2, h1, h0]
    exact three_feet_nontrivial hnc
  · intro p hp
    apply span_eq_line_of_collinear_nontrivial
    · exact (collinear_orthogonalProjectionSpan_faceOpposite_iff_mem_circumsphere s p).mpr hp
    · rw [h2, h1, h0]
      exact three_feet_nontrivial hnc
  · rw [h2, h1, orthogonalProjection_eq_self_iff.mpr (left_mem_affineSpan_pair ℝ a b),
      orthogonalProjection_eq_self_iff.mpr (left_mem_affineSpan_pair ℝ a c)]
    simp only [Set.insert_idem]
    change line[ℝ, a, s.altitudeFoot 0] = s.altitude 0
    rw [AffineSubspace.affineSpan_pair_comm, s.affineSpan_pair_altitudeFoot_eq_altitude]
  · intro p hp
    rw [h2, h1, h0, orthogonalProjection_line_eq_right_of_isDiameter hp (s.mem_circumsphere 1),
      orthogonalProjection_line_eq_right_of_isDiameter hp (s.mem_circumsphere 2)]
    apply le_antisymm (affineSpan_le.mpr ?_) (affineSpan_mono _ ?_)
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact left_mem_affineSpan_pair ℝ b c
      · exact right_mem_affineSpan_pair ℝ b c
      · exact orthogonalProjection_mem _
    · exact Set.pair_subset (by simp) (by simp)

end Affine.Simplex
