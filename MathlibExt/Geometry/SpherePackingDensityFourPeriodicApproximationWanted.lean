/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDensityFour
import Mathlib.MeasureTheory.Function.Floor

/-!
# Periodic packings approach the optimal density in dimension four

This module defines the statement `periodicApproximation`: for every real `ε > 0` there is a
periodic packing `P` of congruent balls in `ℝ⁴` with `Δ₄ ≤ upperDensity P + ε`, where `Δ₄` is the
sphere-packing density `spherePackingDensity4`. It proves it as `periodicApproximation_wanted`.

Source: H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of
Mathematics 157 (2003), 689--714, arXiv:math/0110009, introduction and Appendix A.

The proof is the periodization argument. Space is cut into the half-open grid cubes of a side
`a`, the fibers of the coordinatewise floor map, and volumes are compared through the countable
sums over these cubes: if every cube meets a set `U` in volume at most `M`, then
`a ^ 4 * vol (U ∩ B(p, R)) ≤ M * vol (B(p, R + 2a))`, and if every cube meets `U` in volume at
least `M`, then `M * vol (B(p, R - 2a)) ≤ a ^ 4 * vol (U ∩ B(p, R))`, since a cube has diameter at
most `2a`.

If `Δ₄ ≤ ε`, the packing with no centers is periodic and suffices. Otherwise, with `η = ε / 4`,
take a packing `Q` of radius `r` whose upper density exceeds `Δ₄ - η`, the cube side
`a = 16 r / η`, and a radius `R ≥ 8 a / η` and a point `p` at which the covered fraction of
`B(p, R)` exceeds `Δ₄ - η`. The first comparison gives a grid cube `K` of side `a` in which the
region covered by `Q` has volume more than `(Δ₄ - η) a ^ 4 (R / (R + 2a)) ^ 4`. The centers of `Q`
in the box obtained from `K` by moving each face outward by `r` form a finite set, and its
translates by the lattice `(a + 4r) ℤ⁴` are the centers of a periodic packing of radius `r`.
Every grid cube of side `a + 4r` of a shifted grid contains a translate of the part of the region
covered by `Q` inside `K`, so the second comparison bounds the covered fraction of `B(0, R')` from
below for every `R' ≥ 8 (a + 4r) / η`; Bernoulli's inequality turns these bounds into `Δ₄ - ε`.
-/

@[expose] public section

open Filter MeasureTheory

namespace MathlibExt.Geometry.SpherePackingDensityFourWanted

noncomputable section

/-- **Statement that periodic packings approach the optimal density in dimension four.** For a
packing $Q$ of congruent balls in $\mathbb{R}^4$, let its upper density $\overline{\delta}(Q)$ be
the limit superior, as $R \to \infty$, of the supremum over all points $p$ of the fraction of the
volume of the open ball $B(p, R)$ covered by the closed balls of $Q$, and let the sphere packing
density $\Delta_4$ of $\mathbb{R}^4$ be the supremum of $\overline{\delta}(Q)$ over all such
packings $Q$. This is the proposition that for every real $\varepsilon > 0$ there is a periodic
packing $P$ of congruent balls in $\mathbb{R}^4$, meaning that its set of centers is a finite
union of translates of the lattice $\mathbb{Z}b_1 + \mathbb{Z}b_2 + \mathbb{Z}b_3 + \mathbb{Z}b_4$
for some basis $b_1, \dots, b_4$ of $\mathbb{R}^4$, such that
$\Delta_4 \le \overline{\delta}(P) + \varepsilon$.

Source: CE2003 introduction and Appendix A, periodic packings come arbitrarily
close to the greatest density. Positive error does not assert attainment. -/
def periodicApproximation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : Packing,
    P.IsPeriodic ∧ spherePackingDensity4 ≤ upperDensity P + ENNReal.ofReal ε

open Metric Set

/-- The index of the half-open grid cube of side `a` and origin `o` containing `x`: its
`i`-th coordinate is `⌊(x i - o i) / a⌋`. -/
private def cellIdx (a : ℝ) (o : Fin 4 → ℝ) (x : Space) : Fin 4 → ℤ :=
  fun i => ⌊(x i - o i) / a⌋

/-- The half-open grid cube of side `a` and origin `o` with index `k`. -/
private def cell (a : ℝ) (o : Fin 4 → ℝ) (k : Fin 4 → ℤ) : Set Space := cellIdx a o ⁻¹' {k}

private lemma measurable_cellIdx (a : ℝ) (o : Fin 4 → ℝ) : Measurable (cellIdx a o) :=
  measurable_pi_iff.2 fun i =>
    Int.measurable_floor.comp
      (((PiLp.continuous_apply 2 _ i).measurable.sub_const _).div_const _)

private lemma measurableSet_cell (a : ℝ) (o : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    MeasurableSet (cell a o k) :=
  measurable_cellIdx a o (measurableSet_singleton k)

private lemma mem_cell {a : ℝ} (ha : 0 < a) {o : Fin 4 → ℝ} {k : Fin 4 → ℤ} {x : Space} :
    x ∈ cell a o k ↔ ∀ i, o i + a * k i ≤ x i ∧ x i < o i + a * k i + a := by
  simp only [cell, cellIdx, mem_preimage, mem_singleton_iff, funext_iff, Int.floor_eq_iff,
    le_div_iff₀ ha, div_lt_iff₀ ha]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

private lemma volume_cell {a : ℝ} (ha : 0 < a) (o : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    volume (cell a o k) = ENNReal.ofReal (a ^ 4) := by
  have hc : cell a o k = WithLp.ofLp ⁻¹'
      (Set.pi univ fun i => Ico (o i + a * k i) (o i + a * k i + a)) := by
    ext x
    simp only [mem_cell ha, mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_Ico]
  rw [hc, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp [ENNReal.ofReal_pow ha.le]

private lemma iUnion_cell (a : ℝ) (o : Fin 4 → ℝ) : (⋃ k, cell a o k) = univ := by
  ext x; simp [cell]

private lemma pairwise_disjoint_cell (a : ℝ) (o : Fin 4 → ℝ) :
    Pairwise (Function.onFun Disjoint (cell a o)) := fun _ _ h =>
  (Set.disjoint_singleton.2 h).preimage _

private lemma volume_eq_tsum_cell (a : ℝ) (o : Fin 4 → ℝ) (A : Set Space) :
    volume A = ∑' k, volume (A ∩ cell a o k) := by
  rw [← Measure.restrict_apply_univ, ← iUnion_cell a o,
    measure_iUnion (pairwise_disjoint_cell a o) (measurableSet_cell a o)]
  refine tsum_congr fun k => ?_
  rw [Measure.restrict_apply (measurableSet_cell a o k), inter_comm]

private lemma dist_le_of_coord {x y : Space} {s : ℝ} (h : ∀ i, |x i - y i| ≤ s) :
    dist x y ≤ 2 * s := by
  have hs : 0 ≤ s := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i, dist (x i) (y i) ^ 2 ≤ (2 * s) ^ 2 := by
    have : ∀ i, dist (x i) (y i) ^ 2 ≤ s ^ 2 := fun i => by
      rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin 4, s ^ 2 := Finset.sum_le_sum fun i _ => this i
      _ = (2 * s) ^ 2 := by simp; ring
  calc √(∑ i, dist (x i) (y i) ^ 2) ≤ √((2 * s) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * s := Real.sqrt_sq (by positivity)

private lemma abs_coord_le_dist (x y : Space) (i : Fin 4) : |x i - y i| ≤ dist x y := by
  simpa [Real.dist_eq] using PiLp.dist_apply_le x y i

private lemma cell_subset_ball {a : ℝ} (ha : 0 < a) {o : Fin 4 → ℝ} {k : Fin 4 → ℤ} {p : Space}
    {ρ : ℝ} (h : (cell a o k ∩ ball p ρ).Nonempty) : cell a o k ⊆ ball p (ρ + 2 * a) := by
  obtain ⟨y, hy, hyp⟩ := h
  intro x hx
  have hxy : dist x y ≤ 2 * a := dist_le_of_coord fun i => by
    have h1 := (mem_cell ha).1 hx i
    have h2 := (mem_cell ha).1 hy i
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [mem_ball] at hyp ⊢
  linarith [dist_triangle x y p]

/-- If every grid cube of side `a` meets `U` in volume at most `M`, then
`a ^ 4 * vol (U ∩ B(p, R)) ≤ M * vol (B(p, R + 2a))`. -/
private lemma mul_volume_inter_ball_le {a : ℝ} (ha : 0 < a) (o : Fin 4 → ℝ) (U : Set Space)
    (M : ENNReal) (hM : ∀ k, volume (U ∩ cell a o k) ≤ M) (p : Space) (R : ℝ) :
    ENNReal.ofReal (a ^ 4) * volume (U ∩ ball p R) ≤ M * volume (ball p (R + 2 * a)) := by
  rw [volume_eq_tsum_cell a o (U ∩ ball p R), volume_eq_tsum_cell a o (ball p (R + 2 * a)),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  by_cases h : (cell a o k ∩ ball p R).Nonempty
  · have hsub := cell_subset_ball ha h
    rw [inter_eq_right.2 hsub, volume_cell ha, mul_comm M]
    gcongr
    exact (measure_mono (by intro x hx; exact ⟨hx.1.1, hx.2⟩)).trans (hM k)
  · have : U ∩ ball p R ∩ cell a o k = ∅ := by
      rw [not_nonempty_iff_eq_empty] at h
      ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, hb⟩, hc⟩
      exact (h ▸ (⟨hc, hb⟩ : x ∈ cell a o k ∩ ball p R) : x ∈ (∅ : Set Space))
    simp [this]

/-- If every grid cube of side `a` meets `U` in volume at least `M`, then
`M * vol (B(p, R - 2a)) ≤ a ^ 4 * vol (U ∩ B(p, R))`. -/
private lemma mul_volume_ball_le {a : ℝ} (ha : 0 < a) (o : Fin 4 → ℝ) (U : Set Space)
    (M : ENNReal) (hM : ∀ k, M ≤ volume (U ∩ cell a o k)) (p : Space) (R : ℝ) :
    M * volume (ball p (R - 2 * a)) ≤ ENNReal.ofReal (a ^ 4) * volume (U ∩ ball p R) := by
  rw [volume_eq_tsum_cell a o (U ∩ ball p R), volume_eq_tsum_cell a o (ball p (R - 2 * a)),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  by_cases h : (cell a o k ∩ ball p (R - 2 * a)).Nonempty
  · have hsub : cell a o k ⊆ ball p R := by
      simpa using cell_subset_ball ha h
    have h1 : U ∩ ball p R ∩ cell a o k = U ∩ cell a o k := by
      ext x; constructor
      · rintro ⟨⟨hu, -⟩, hc⟩; exact ⟨hu, hc⟩
      · rintro ⟨hu, hc⟩; exact ⟨⟨hu, hsub hc⟩, hc⟩
    rw [h1, mul_comm (ENNReal.ofReal _)]
    gcongr
    · exact hM k
    · exact (measure_mono inter_subset_right).trans (volume_cell ha o k).le
  · have : ball p (R - 2 * a) ∩ cell a o k = ∅ := by
      rw [not_nonempty_iff_eq_empty, inter_comm] at h; exact h
    simp [this]

private lemma volume_ball_eq (p : Space) {R : ℝ} (hR : 0 ≤ R) :
    volume (ball p R) = ENNReal.ofReal (R ^ 4 * (Real.pi ^ 2 / 2)) := by
  rw [Measure.addHaar_ball volume p hR, finrank_euclideanSpace_fin, ← unitBallVolume4,
    unitBallVolume4_eq, ENNReal.ofReal_mul (by positivity)]

/-- The standard basis of `ℝ⁴` scaled by `a`; its integer span is the lattice `a ℤ⁴`. -/
private def latBasis {a : ℝ} (ha : 0 < a) : Module.Basis (Fin 4) ℝ Space :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.isUnitSMul (w := fun _ => a) fun _ => ha.ne'.isUnit

private lemma latBasis_apply {a : ℝ} (ha : 0 < a) (j : Fin 4) :
    latBasis ha j = a • EuclideanSpace.single j 1 := by
  rw [latBasis, Module.Basis.isUnitSMul_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]

private lemma coord_of_mem_span {a : ℝ} (ha : 0 < a) {w : Space}
    (hw : w ∈ Submodule.span ℤ (Set.range (latBasis ha))) (i : Fin 4) : ∃ n : ℤ, w i = a * n := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨if i = j then 1 else 0, ?_⟩
    rw [latBasis_apply]
    by_cases h : i = j <;> simp [h]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨n + m, by simp [hn, hm]; ring⟩
  | smul z x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨z * n, by simp [hn]; ring⟩

private lemma mem_span_of_coord {a : ℝ} (ha : 0 < a) (j : Fin 4 → ℤ) :
    (WithLp.toLp 2 fun i => a * j i : Space) ∈ Submodule.span ℤ (Set.range (latBasis ha)) := by
  have : (WithLp.toLp 2 fun i => a * j i : Space) = ∑ i, j i • latBasis ha i := by
    ext m
    simp [latBasis_apply, Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The centers of `Q` in the box `∏ i, [a k i - r, a k i + a + r]`: the grid cube of side `a`
and index `k`, enlarged by the radius `r` of `Q`. -/
private def boxCenters (Q : Packing) (a : ℝ) (k : Fin 4 → ℤ) : Set Space :=
  {c ∈ Q.centers | ∀ i, a * k i - Q.radius ≤ c i ∧ c i ≤ a * k i + a + Q.radius}

private lemma boxCenters_finite (Q : Packing) (a : ℝ) (k : Fin 4 → ℤ) :
    (boxCenters Q a k).Finite := by
  set z : Space := WithLp.toLp 2 fun i => a * k i
  have hsub : boxCenters Q a k ⊆ closedBall z (2 * (|a| + Q.radius)) := by
    rintro c ⟨-, hc⟩
    rw [mem_closedBall]
    refine dist_le_of_coord fun i => ?_
    have := hc i
    simp only [z]
    rw [abs_le]
    constructor <;> linarith [Q.radius_pos, le_abs_self a, neg_abs_le a]
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1
    ((isCompact_closedBall z _).totallyBounded.subset hsub) Q.radius Q.radius_pos
  have hsep := isBallPacking_iff_pairwise_dist.1 Q.interior_disjoint
  refine (ht.biUnion fun y _ =>
    (?_ : (boxCenters Q a k ∩ ball y Q.radius).Subsingleton).finite).subset ?_
  · rintro c ⟨hc, hcy⟩ c' ⟨hc', hc'y⟩
    by_contra hne
    have := hsep hc.1 hc'.1 hne
    rw [mem_ball] at hcy hc'y
    linarith [dist_triangle_right c c' y]
  · intro c hc
    obtain ⟨y, hy, hcy⟩ := mem_iUnion₂.1 (hcover hc)
    exact mem_iUnion₂.2 ⟨y, hy, hc, hcy⟩

private lemma period_pos (Q : Packing) {a : ℝ} (ha : 0 < a) : 0 < a + 4 * Q.radius := by
  linarith [Q.radius_pos]

private lemma periodize_isBallPacking (Q : Packing) {a : ℝ} (ha : 0 < a) (k : Fin 4 → ℤ) :
    IsBallPacking (⋃ c ∈ (boxCenters_finite Q a k).toFinset, (fun w : Space => c + w) ''
      (Submodule.span ℤ (Set.range (latBasis (period_pos Q ha))) : Set Space)) Q.radius := by
  rw [isBallPacking_iff_pairwise_dist]
  have hsep := isBallPacking_iff_pairwise_dist.1 Q.interior_disjoint
  rintro x hx y hy hxy
  simp only [Finite.mem_toFinset, mem_iUnion, mem_image, SetLike.mem_coe] at hx hy
  obtain ⟨c, hc, w, hw, rfl⟩ := hx
  obtain ⟨c', hc', w', hw', rfl⟩ := hy
  by_cases hww : w = w'
  · subst hww
    have hcc : c ≠ c' := by rintro rfl; exact hxy rfl
    rw [dist_add_right]
    exact hsep hc.1 hc'.1 hcc
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ w' i := by
      by_contra! h
      exact hww (PiLp.ext h)
    obtain ⟨n, hn⟩ := coord_of_mem_span (period_pos Q ha) hw i
    obtain ⟨m, hm⟩ := coord_of_mem_span (period_pos Q ha) hw' i
    have hnm : n ≠ m := by rintro rfl; exact hi (hn.trans hm.symm)
    refine le_trans ?_ (abs_coord_le_dist _ _ i)
    simp only [PiLp.add_apply, hn, hm]
    have h1 := hc.2 i
    have h2 := hc'.2 i
    have hr := Q.radius_pos
    rcases lt_or_gt_of_ne hnm with h | h
    · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.2 h
      have := mul_le_mul_of_nonneg_left h' (period_pos Q ha).le
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.2 h
      have := mul_le_mul_of_nonneg_left h' (period_pos Q ha).le
      exact le_trans (by linarith) (le_abs_self _)

/-- The packing of radius `r` whose centers are the translates of `boxCenters Q a k` by the
lattice `(a + 4r) ℤ⁴`, where `r` is the radius of `Q`. -/
private def periodize (Q : Packing) {a : ℝ} (ha : 0 < a) (k : Fin 4 → ℤ) : Packing where
  radius := Q.radius
  radius_pos := Q.radius_pos
  centers := ⋃ c ∈ (boxCenters_finite Q a k).toFinset, (fun w : Space => c + w) ''
      (Submodule.span ℤ (Set.range (latBasis (period_pos Q ha))) : Set Space)
  interior_disjoint := periodize_isBallPacking Q ha k

private lemma periodize_isPeriodic (Q : Packing) {a : ℝ} (ha : 0 < a) (k : Fin 4 → ℤ) :
    (periodize Q ha k).IsPeriodic :=
  ⟨latBasis (period_pos Q ha), (boxCenters_finite Q a k).toFinset, rfl⟩

private lemma volume_le_periodize (Q : Packing) {a : ℝ} (ha : 0 < a) (k j : Fin 4 → ℤ) :
    volume (packingRegion Q ∩ cell a 0 k) ≤ volume (packingRegion (periodize Q ha k) ∩
      cell (a + 4 * Q.radius) (fun i => a * k i) j) := by
  set v : Space := WithLp.toLp 2 fun i => (a + 4 * Q.radius) * j i with hv
  rw [← measure_preimage_add_right volume (-v)]
  refine measure_mono ?_
  rintro y ⟨hyU, hyc⟩
  obtain ⟨c, hc, hyb⟩ : ∃ c ∈ Q.centers, y + -v ∈ closedBall c Q.radius := by
    simpa [packingRegion, packedBall] using hyU
  have hcell := (mem_cell ha).1 hyc
  rw [mem_closedBall] at hyb
  have hr := Q.radius_pos
  have hcbox : c ∈ boxCenters Q a k := ⟨hc, fun i => by
    have h1 := abs_coord_le_dist (y + -v) c i
    have h2 := hcell i
    rw [abs_le] at h1
    simp only [Pi.zero_apply, zero_add] at h2
    constructor <;> linarith⟩
  refine ⟨?_, ?_⟩
  · simp only [packingRegion, packedBall, mem_iUnion]
    refine ⟨c + v, ?_, ?_⟩
    · simp only [periodize, Finite.mem_toFinset, mem_iUnion, mem_image, SetLike.mem_coe]
      exact ⟨c, hcbox, v, mem_span_of_coord (period_pos Q ha) j, rfl⟩
    · rw [mem_closedBall]
      have : y = (y + -v) + v := by abel
      rw [this, dist_add_right]
      exact hyb
  · rw [mem_cell (period_pos Q ha)]
    intro i
    have h2 := hcell i
    simp only [PiLp.add_apply, PiLp.neg_apply, hv, Pi.zero_apply, zero_add] at h2
    constructor <;> nlinarith

private lemma pow_four_ge {η x y : ℝ} (hη : η ≤ 4) (hy : 0 ≤ y) (h : (1 - η / 4) * y ≤ x) :
    (1 - η) * y ^ 4 ≤ x ^ 4 := by
  have h0 : 0 ≤ (1 - η / 4) * y := mul_nonneg (by linarith) hy
  have hb : 1 - η ≤ (1 - η / 4) ^ 4 := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(η / 4) by linarith) 4
    have e : (1 + -(η / 4)) ^ 4 = (1 - η / 4) ^ 4 := by ring
    push_cast at this
    linarith
  calc (1 - η) * y ^ 4 ≤ (1 - η / 4) ^ 4 * y ^ 4 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = ((1 - η / 4) * y) ^ 4 := by ring
    _ ≤ x ^ 4 := pow_le_pow_left₀ h0 h 4

private lemma combine_bounds {d η X₁ X₂ X₃ Y₁ Y₂ Y₃ : ℝ} (hd : d ≤ 1) (hdη : η ≤ d) (hη : 0 ≤ η)
    (hY₁ : 0 ≤ Y₁) (hY₂ : 0 ≤ Y₂) (hY₃ : 0 ≤ Y₃) (h₁ : (1 - η) * Y₁ ≤ X₁)
    (h₂ : (1 - η) * Y₂ ≤ X₂) (h₃ : (1 - η) * Y₃ ≤ X₃) :
    (d - 4 * η) * (Y₁ * Y₂ * Y₃) ≤ (d - η) * (X₁ * X₂ * X₃) := by
  have hη' : 0 ≤ 1 - η := by linarith
  have hX : (1 - η) ^ 3 * (Y₁ * Y₂ * Y₃) ≤ X₁ * X₂ * X₃ := by
    calc (1 - η) ^ 3 * (Y₁ * Y₂ * Y₃) = ((1 - η) * Y₁) * ((1 - η) * Y₂) * ((1 - η) * Y₃) := by
          ring
      _ ≤ X₁ * X₂ * X₃ := by
          have hp₁ : 0 ≤ (1 - η) * Y₁ := mul_nonneg hη' hY₁
          have hp₂ : 0 ≤ (1 - η) * Y₂ := mul_nonneg hη' hY₂
          have hp₃ : 0 ≤ (1 - η) * Y₃ := mul_nonneg hη' hY₃
          exact mul_le_mul (mul_le_mul h₁ h₂ hp₂ (hp₁.trans h₁)) h₃ hp₃
            (mul_nonneg (hp₁.trans h₁) (hp₂.trans h₂))
  have hcube : 1 - 3 * η ≤ (1 - η) ^ 3 := by nlinarith [sq_nonneg η]
  have hc : d - 4 * η ≤ (d - η) * (1 - η) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hcube (show 0 ≤ d - η by linarith)]
  calc (d - 4 * η) * (Y₁ * Y₂ * Y₃) ≤ (d - η) * (1 - η) ^ 3 * (Y₁ * Y₂ * Y₃) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (d - η) * ((1 - η) ^ 3 * (Y₁ * Y₂ * Y₃)) := by ring
    _ ≤ (d - η) * (X₁ * X₂ * X₃) := mul_le_mul_of_nonneg_left hX (by linarith)

private lemma le_upperDensity (P : Packing) (b : ENNReal) (R₁ : PositiveRadius)
    (h : ∀ R : PositiveRadius, R₁ ≤ R → b ≤ finiteRadiusDensity P 0 R) : b ≤ upperDensity P := by
  have : Nonempty PositiveRadius := ⟨R₁⟩
  refine le_limsup_of_frequently_le (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop R₁] with R hR
  exact (h R hR).trans (le_iSup (fun p => finiteRadiusDensity P p R) 0)

/-- **Periodic packings approach the optimal density in dimension four.** For a packing $Q$ of
congruent balls in $\mathbb{R}^4$, let its upper density $\overline{\delta}(Q)$ be the limit
superior, as $R \to \infty$, of the supremum over all points $p$ of the fraction of the volume of
the open ball $B(p, R)$ covered by the closed balls of $Q$, and let the sphere packing density
$\Delta_4$ of $\mathbb{R}^4$ be the supremum of $\overline{\delta}(Q)$ over all such packings $Q$.
Then for every real $\varepsilon > 0$ there is a periodic packing $P$ of congruent balls in
$\mathbb{R}^4$, meaning that its set of centers is a finite union of translates of the lattice
$\mathbb{Z}b_1 + \mathbb{Z}b_2 + \mathbb{Z}b_3 + \mathbb{Z}b_4$ for some basis $b_1, \dots, b_4$ of
$\mathbb{R}^4$, such that $\Delta_4 \le \overline{\delta}(P) + \varepsilon$.

Source: CE2003 introduction and Appendix A. Known periodic approximation;
no Lean proof supplied and no exact optimum-attainment claim. -/
public theorem periodicApproximation_wanted : periodicApproximation := by
  intro ε hε
  have hΔ1 : spherePackingDensity4 ≤ 1 := upperBound_trivial_proved
  have hΔt : spherePackingDensity4 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hΔ1
  set d := spherePackingDensity4.toReal with hd_def
  have hΔd : spherePackingDensity4 = ENNReal.ofReal d := (ENNReal.ofReal_toReal hΔt).symm
  have hd1 : d ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hΔ1
  by_cases hdε : d ≤ ε
  · refine ⟨⟨1, one_pos, ∅, Set.pairwiseDisjoint_empty⟩,
      ⟨(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, ∅, by simp⟩, ?_⟩
    rw [hΔd]
    exact (ENNReal.ofReal_le_ofReal hdε).trans le_add_self
  push Not at hdε
  set η := ε / 4 with hη
  have hηpos : 0 < η := by positivity
  have hdη : 0 < d - η := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : Packing, ENNReal.ofReal (d - η) < upperDensity Q := by
    have : ENNReal.ofReal (d - η) < spherePackingDensity4 := by
      rw [hΔd]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    exact lt_iSup_iff.1 this
  have hr := Q.radius_pos
  set a := 16 * Q.radius / η with ha_def
  have ha : 0 < a := by positivity
  have hηa : η * a = 16 * Q.radius := by rw [ha_def]; field_simp
  have ha' : 0 < a + 4 * Q.radius := period_pos Q ha
  have : Nonempty PositiveRadius := ⟨⟨1, one_pos⟩⟩
  obtain ⟨R, hRQ, hR0⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault) hQ).and_eventually
    (eventually_ge_atTop (⟨8 * a / η, by positivity⟩ : PositiveRadius))).exists
  obtain ⟨p, hp⟩ := lt_iSup_iff.1 hRQ
  have hRpos := R.2
  have hR0' : 8 * a ≤ (R : ℝ) * η := (div_le_iff₀ hηpos).1 hR0
  have hlt : ENNReal.ofReal (d - η) * volume (ball p R) <
      volume (packingRegion Q ∩ ball p R) := by
    rwa [finiteRadiusDensity, coveredBallFraction, ENNReal.lt_div_iff_mul_lt
      (Or.inl (observationVolume_ne_zero p R)) (Or.inl (observationVolume_ne_top p R))] at hp
  set m : ℝ := (d - η) * a ^ 4 * (R : ℝ) ^ 4 / ((R : ℝ) + 2 * a) ^ 4 with hm
  have hm0 : 0 ≤ m := by positivity
  obtain ⟨k, hk⟩ : ∃ k, ENNReal.ofReal m < volume (packingRegion Q ∩ cell a 0 k) := by
    by_contra! H
    have h1 := mul_volume_inter_ball_le ha 0 (packingRegion Q) _ H p R
    have h2 : ENNReal.ofReal m * volume (ball p (R + 2 * a)) =
        ENNReal.ofReal (a ^ 4) * (ENNReal.ofReal (d - η) * volume (ball p R)) := by
      rw [volume_ball_eq p (by positivity), volume_ball_eq p hRpos.le, ← ENNReal.ofReal_mul hm0,
        ← ENNReal.ofReal_mul hdη.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hm]
      field_simp
    rw [h2] at h1
    exact absurd h1 (not_le.2
      ((ENNReal.mul_lt_mul_iff_right (by positivity) ENNReal.ofReal_ne_top).2 hlt))
  refine ⟨periodize Q ha k, periodize_isPeriodic Q ha k, ?_⟩
  have hPM : ∀ j, ENNReal.ofReal m ≤ volume (packingRegion (periodize Q ha k) ∩
      cell (a + 4 * Q.radius) (fun i => a * k i) j) :=
    fun j => hk.le.trans (volume_le_periodize Q ha k j)
  have hgoal : ENNReal.ofReal (d - ε) ≤ upperDensity (periodize Q ha k) := by
    refine le_upperDensity _ _ ⟨8 * (a + 4 * Q.radius) / η, by positivity⟩ fun R' hR' => ?_
    have hR'1 : 8 * (a + 4 * Q.radius) ≤ (R' : ℝ) * η := (div_le_iff₀ hηpos).1 hR'
    have hR'pos := R'.2
    have hR'2 : 0 ≤ (R' : ℝ) - 2 * (a + 4 * Q.radius) := by nlinarith
    rw [finiteRadiusDensity, coveredBallFraction, ENNReal.le_div_iff_mul_le
      (Or.inl (observationVolume_ne_zero 0 R')) (Or.inl (observationVolume_ne_top 0 R'))]
    have hC := mul_volume_ball_le ha' (fun i => a * k i) _ _ hPM 0 R'
    rw [← ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal ((a + 4 * Q.radius) ^ 4))
      (by positivity) ENNReal.ofReal_ne_top]
    refine le_trans ?_ hC
    rw [volume_ball_eq 0 hR'pos.le, volume_ball_eq 0 hR'2, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hm0]
    apply ENNReal.ofReal_le_ofReal
    rw [hm, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 := pow_four_ge (η := η) (x := a) (y := a + 4 * Q.radius) (by linarith) ha'.le
      (by nlinarith)
    have h2 := pow_four_ge (η := η) (x := (R : ℝ)) (y := (R : ℝ) + 2 * a) (by linarith)
      (by positivity) (by nlinarith)
    have h3 := pow_four_ge (η := η) (x := (R' : ℝ) - 2 * (a + 4 * Q.radius)) (y := (R' : ℝ))
      (by linarith) hR'pos.le (by nlinarith)
    have hc := combine_bounds hd1 (by linarith) hηpos.le (by positivity)
      (by positivity) (by positivity) h1 h2 h3
    have hπ : 0 ≤ Real.pi ^ 2 / 2 := by positivity
    have := mul_le_mul_of_nonneg_right hc hπ
    rw [hη] at this ⊢
    nlinarith
  rw [hΔd]
  calc ENNReal.ofReal d = ENNReal.ofReal ((d - ε) + ε) := by ring_nf
    _ ≤ ENNReal.ofReal (d - ε) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ ≤ upperDensity (periodize Q ha k) + ENNReal.ofReal ε := by gcongr

end
end MathlibExt.Geometry.SpherePackingDensityFourWanted
