/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CoveringNumbers

/-!
# Open-ball covers at fixed relative radius

An optimal finite cover of the open Euclidean unit ball transports to an optimal cover of every
ball with the same ratio of radii. For a cover by unequal balls, their radius powers must sum to
at least the radius power of the ball being covered.
-/

public section

open Metric Set MeasureTheory Filter

namespace OpenBallCoverProfile

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {c : Fin k → E} {δ R : ℝ} (hR : 0 < R) (a : E) :
    (ball (0 : E) 1 ⊆ ⋃ i, ball (c i) δ) ↔
      ball a R ⊆ ⋃ i, ball (a + R • c i) (R * δ) := by
  have hdist (x z : E) : dist (a + R • x) (a + R • z) = R * dist x z := by
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hR.le]
  have hmem (x : E) : a + R • x ∈ ball a R ↔ x ∈ ball (0 : E) 1 := by
    have H := hdist x 0
    simp only [smul_zero, add_zero] at H
    rw [mem_ball, mem_ball, H]; nth_rw 2 [← mul_one R]
    exact mul_lt_mul_iff_right₀ hR
  constructor
  · intro h y hy
    let x := R⁻¹ • (y - a)
    have he : a + R • x = y := by simp [x, smul_smul, hR.ne']
    obtain ⟨i, hi⟩ := mem_iUnion.mp (h ((hmem x).mp (he ▸ hy)))
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [← he, mem_ball, hdist]; exact mul_lt_mul_of_pos_left hi hR
  · intro h x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (h ((hmem x).mpr hx))
    rw [mem_ball, hdist] at hi
    exact mem_iUnion.mpr ⟨i, (mul_lt_mul_iff_right₀ hR).mp hi⟩

/-- **A radius-power lower bound for every finite cover of a Euclidean ball.**
If an open ball of positive radius $R$ in $\mathbb R^d$ is contained in the union of $k$ open
balls with positive radii $r_i$, then $R^d\leq\sum_{i=1}^k r_i^d$. No condition is imposed on
the centers of the covering balls.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise
10.3.9, p. 115, asks for a uniform number of covering balls of bounded radius. The necessary
volume bound for arbitrary positive radii is derived here. -/
theorem radius_pow_le_sum {d k : ℕ} {R : ℝ} (hR : 0 < R) {a : EuclideanSpace ℝ (Fin d)}
    {c : Fin k → EuclideanSpace ℝ (Fin d)} {r : Fin k → ℝ} (hr : ∀ i, 0 < r i)
    (hc : ball a R ⊆ ⋃ i, ball (c i) (r i)) : R ^ d ≤ ∑ i, r i ^ d := by
  let u := volume (ball (0 : Space d) 1)
  have hvol (x : Space d) {s : ℝ} (hs : 0 < s) : volume (ball x s) = ENNReal.ofReal (s ^ d) * u :=
    by simpa only [finrank_euclideanSpace_fin] using volume.addHaar_ball_of_pos x hs
  have H := (measure_mono hc (μ := volume)).trans (measure_iUnion_le _)
  rw [hvol _ hR, tsum_fintype] at H
  simp only [fun i => hvol (c i) (hr i), ← Finset.sum_mul] at H
  have hc' := (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne).mp H
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg (hr i).le _)] at hc'
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => pow_nonneg (hr i).le _)).mp hc'

/-- **A finite cover of a closed Euclidean ball by strictly open balls.**
For $R\ge0$ and $\delta>0$, a closed Euclidean ball about the origin in $\mathbb R^d$ has a
cover by at most $(1+2R/\delta)^d$ open balls of radius $\delta$ with centers in the closed
ball. Every point is at distance strictly less than $\delta$ from one of these centers, even
when the bound on the cardinality is an integer.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise
10.3.9, p. 115, asks about uniform covers of open balls. The closed target and the bound for
strictly open covering balls are derived here from the existing closed-net estimate. -/
theorem exists_strict_net {d : ℕ} {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)), (∀ c ∈ C, ‖c‖ ≤ R) ∧
      (∀ x, ‖x‖ ≤ R → ∃ c ∈ C, dist x c < δ) ∧ (C.card : ℝ) ≤ (1 + 2 * R / δ) ^ d := by
  let f (s : ℝ) := (1 + 2 * R / s) ^ d
  have hcont : ContinuousAt f δ := by unfold f; fun_prop (disch := exact hδ.ne')
  have hnear := hcont.eventually_lt continuousAt_const (Nat.lt_floor_add_one (f δ))
  have H : ∀ᶠ s in nhdsWithin δ (Iio δ), (0 < s ∧ s < δ) ∧ f s < (⌊f δ⌋₊ : ℝ) + 1 :=
    (((lt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).and
      (hnear.filter_mono nhdsWithin_le_nhds)
  obtain ⟨s, ⟨hs, hlt⟩, hround⟩ := H.exists
  obtain ⟨C, hC, hcov, hcard⟩ := euclidean_ball_net (m := d) hR hs
  have hk : C.card < ⌊f δ⌋₊ + 1 := by exact_mod_cast hcard.trans_lt hround
  refine ⟨C, hC, fun x hx => ?_, ?_⟩
  · obtain ⟨c, hc, hxc⟩ := hcov x hx
    exact ⟨c, hc, hxc.trans_lt hlt⟩
  · exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)).trans (Nat.floor_le (by dsimp [f]; positivity))

private theorem exists_cover {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∃ c : Fin k → Space d, ball 0 1 ⊆ ⋃ i, ball (c i) δ := by
  obtain ⟨C, -, hc, -⟩ := exists_strict_net (d := d) zero_le_one hδ
  let c (i : Fin C.card) := (C.equivFin.symm i).val
  refine ⟨C.card, c, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hc x (by simpa using (show dist x 0 ≤ 1 from hx.le))
  refine mem_iUnion.mpr ⟨C.equivFin ⟨y, hy⟩, ?_⟩
  simpa [c, mem_ball] using hxy

/-- **One optimal open-ball cover works at every center and scale.**
Fix a dimension $d$ and a positive radius ratio $\delta$. There are $k$ centers $c_i$ in
$\mathbb R^d$ such that for every $a$ and $R>0$ the open balls with centers $a+Rc_i$ and radii
$R\delta$ cover the open ball about $a$ of radius $R$. Every cover of that ball by open balls
of radius $R\delta$, even with arbitrary centers, uses at least $k$ balls.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.3, Exercise 10.3.9, p. 115. Its note specifies dependence only on the dimension and radius
ratio. The simultaneous optimality of the transported centers is derived here. -/
theorem exists_optimal_template (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (c : Fin k → EuclideanSpace ℝ (Fin d)), ∀ (a : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      0 < R → (ball a R ⊆ ⋃ i, ball (a + R • c i) (R * δ)) ∧
        ∀ (j : ℕ) (v : Fin j → EuclideanSpace ℝ (Fin d)),
          (ball a R ⊆ ⋃ i, ball (v i) (R * δ)) → k ≤ j := by
  classical
  have H := exists_cover (d := d) hδ
  obtain ⟨c, hc⟩ := Nat.find_spec H
  refine ⟨Nat.find H, c, fun a R hR => ⟨(transport hR a).mp hc, fun j v hv => ?_⟩⟩
  let u (i : Fin j) := R⁻¹ • (v i - a)
  apply Nat.find_min' H
  refine ⟨u, (transport hR a).mpr ?_⟩
  simpa [u, smul_smul, hR.ne'] using hv

end OpenBallCoverProfile
