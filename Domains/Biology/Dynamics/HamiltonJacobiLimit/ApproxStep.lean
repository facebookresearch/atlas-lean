/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.ApproxHelp

/-!
# The approximate subsolution inequality at one maximizer

Draft. At a maximizer `z_j` of `U - ψ` over a closed ball, with room for the window and a Taylor
tolerance `ε₂` for `ψ_x`, the time derivative `ψ_t(z_j)` is at most an explicit bound in terms of
Riemann sums, tails and error terms.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology Metric MeasureTheory Interpolation

namespace ApproxStep

variable {m : ℕ+}

theorem dist_coe_le' (x y : ℝ) : dist (x : Trait) (y : Trait) ≤ |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  simpa [Real.norm_eq_abs] using
    QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := x - y)

/-- The interpolated compensator surface. -/
noncomputable def surf (m : ℕ+) (A : Fin (m : ℕ) → ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  interpolate m (fun i => A i z.1) (z.2 : Trait)

theorem dist_pt_le {t y y₀ : ℝ} {z : ℝ × ℝ} :
    dist ((t, y) : ℝ × ℝ) z ≤ |y - y₀| + dist ((t, y₀) : ℝ × ℝ) z := by
  refine (dist_triangle _ ((t, y₀) : ℝ × ℝ) _).trans (add_le_add ?_ le_rfl)
  rw [Prod.dist_eq, dist_self, Real.dist_eq]; simp

theorem dist_pt_le' {t u y₀ : ℝ} {z : ℝ × ℝ} :
    dist ((u, y₀) : ℝ × ℝ) z ≤ |u - t| + dist ((t, y₀) : ℝ × ℝ) z := by
  refine (dist_triangle _ ((t, y₀) : ℝ × ℝ) _).trans (add_le_add ?_ le_rfl)
  rw [Prod.dist_eq, dist_self, Real.dist_eq]; simp

set_option maxHeartbeats 1000000 in
-- The one-step bound assembles many inequalities; the default heartbeat budget is too small.
/-- **One-step approximate subsolution inequality.** -/
theorem step_sub {K : ℕ} (hK : 1 < K) {b d p : Trait → ℝ} {G : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x) (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y)
    {bbar dbar pbar Lp Lbd N₀ L' CR R₀ R Dg θ : ℝ} (hbb : ∀ x, b x ≤ bbar)
    (hdb : ∀ x, d x ≤ dbar) (hpb : ∀ x, p x ≤ pbar) (hLp : 0 ≤ Lp) (hLbd : 0 ≤ Lbd)
    (hpLip : ∀ x y, |p x - p y| ≤ Lp * dist x y)
    (hbdLip : ∀ x y, |(b x - d x) - (b y - d y)| ≤ Lbd * dist x y)
    (hN0 : 0 < N₀) (hR₀ : 0 ≤ R₀) (hL' : 0 ≤ L')
    (hGr : AntitoneOn G (Ici R₀)) (hGl : MonotoneOn G (Iic (-R₀)))
    (hint : Integrable fun y => G y * Real.exp (L' * |y|)) (hR : R₀ + 1 ≤ R)
    (hh1 : spacing m * Real.log K ≤ 1)
    (hCR : ∑ ℓ, Slopes.wt K m G ℓ * Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|)) ≤ CR)
    (A : Fin (m : ℕ) → ℝ → ℝ) (Yt : Population m) (hn : ∀ j, 2 ≤ Yt j) (hN : ∀ j, N₀ ≤ Yt j)
    (hLip : ∀ j ℓ, exponent K (Yt (j + ℓ)) - exponent K (Yt j) ≤ L' * |Grid.rep (trait m ℓ)|)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {z : ℝ × ℝ} {r ρ ε₂ q : ℝ}
    (hε : ∀ ξ ∈ ball z ρ, |fderiv ℝ ψ ξ (0, 1) - q| ≤ ε₂) (hε₂ : 0 ≤ ε₂) {zj : ℝ × ℝ}
    (hroom : dist zj z + (R / Real.log K + 2 * spacing m) < min ρ r)
    (hmaxj : ∀ y ∈ closedBall z r, surf m A y - ψ y ≤ surf m A zj - ψ zj)
    (hder : ∀ i, HasDerivWithinAt (A i) (LogCount.Lf K m b d p G Yt i) (Iic zj.1) zj.1)
    (hclose : ∀ i, |exponent K (Yt i) - A i zj.1| ≤ θ)
    (hgrad : ∀ i, |A (i + 1) zj.1 - A i zj.1| ≤ spacing m * Dg) :
    fderiv ℝ ψ zj (1, 0) ≤ (b (z.2 : Trait) - d (z.2 : Trait)) +
      Lbd * (2 * spacing m + dist zj z) +
      Real.exp (2 * Real.log K * θ + (|q| * (spacing m * Real.log K) +
        ε₂ * (R + spacing m * Real.log K) + spacing m * Real.log K * Dg)) *
        ((p (z.2 : Trait) + Lp * (R / Real.log K + 2 * spacing m + dist zj z)) *
          ApproxBounds.RS G q (spacing m * Real.log K) (R + 1)) +
      pbar * (2 * Real.exp L' * ∫ y, TailSum.tailF G L' R y) +
      (bbar + 2 * dbar + pbar * CR) / N₀ := by
  obtain ⟨t, y₀⟩ := zj
  set c := Real.log K with hcdef
  have hc : 0 < c := Real.log_pos (by exact_mod_cast hK)
  set δ := spacing m with hδdef
  have hδ : 0 < δ := by rw [hδdef]; unfold spacing; positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
  have hmδ : (m : ℝ) * δ = 1 := by rw [hδdef]; unfold spacing; field_simp
  set ρ₀ := min ρ r
  set dz := dist ((t, y₀) : ℝ × ℝ) z
  have hdz0 : 0 ≤ dz := dist_nonneg
  have hRc : 0 ≤ R / c := div_nonneg (by linarith) hc.le
  set l := ⌊y₀ * m⌋
  set v := idx m l
  set s := y₀ * m - l with hs
  have hs0 : 0 ≤ s := sub_nonneg.2 (Int.floor_le _)
  have hs1 : s < 1 := by have := Int.lt_floor_add_one (y₀ * m); simp only [hs]; linarith
  have hy₀ : y₀ = l * δ + s * δ := by
    have : y₀ = y₀ * m * δ := by rw [mul_assoc, hmδ, mul_one]
    rw [this, show y₀ * m = l + s by simp only [hs]; ring]; ring
  -- Points near `(t, y₀)` stay in the ball.
  have hnear : ∀ y, |y - y₀| ≤ R / c + δ → ((t, y) : ℝ × ℝ) ∈ ball z ρ₀ := fun y hy => by
    rw [mem_ball]
    exact lt_of_le_of_lt dist_pt_le (by linarith)
  have hρ₀r : ρ₀ ≤ r := min_le_right _ _
  have hρ₀ρ : ρ₀ ≤ ρ := min_le_left _ _
  have hmaxS : ∀ y, |y - y₀| ≤ R / c + δ → interpolate m (fun i => A i t) (y : Trait) -
      ψ (t, y) ≤ interpolate m (fun i => A i t) (y₀ : Trait) - ψ (t, y₀) := fun y hy =>
    hmaxj (t, y) (mem_closedBall.2 ((mem_ball.1 (hnear y hy)).le.trans hρ₀r))
  have htay : ∀ y, |y - y₀| ≤ R / c + δ → ψ (t, y) - ψ (t, y₀) ≤
      q * (y - y₀) + ε₂ * |y - y₀| := fun y hy => by
    have h0 : |y₀ - y₀| ≤ R / c + δ := by simp only [sub_self, abs_zero]; positivity
    have := ApproxHelp.abs_sub_sub_le hψ hε (ball_subset_ball hρ₀ρ (hnear y₀ h0))
      (ball_subset_ball hρ₀ρ (hnear y hy))
    linarith [(abs_le.1 this).2]
  -- Vertex comparisons.
  have hcmp : ∀ ℓ, |MutSplit.ycoord K m ℓ| ≤ R →
      c * (A (v + ℓ) t - A v t) ≤ q * MutSplit.ycoord K m ℓ +
        (|q| * (δ * c) + ε₂ * (R + δ * c) + δ * c * Dg) ∧
      c * (A (v + 1 + ℓ) t - A (v + 1) t) ≤ q * MutSplit.ycoord K m ℓ +
        (|q| * (δ * c) + ε₂ * (R + δ * c) + δ * c * Dg) := by
    intro ℓ hℓ
    have hrep : |Grid.rep (trait m ℓ)| ≤ R / c := by
      rw [le_div_iff₀ hc]; unfold MutSplit.ycoord at hℓ; rwa [abs_mul, abs_of_pos hc] at hℓ
    have h := Approx.vertex_le (A := fun i => A i t) (φ := fun y => ψ (t, y)) (y₀ := y₀)
      (ρ := R / c + δ) (q := q) (ε := ε₂) (Dg := Dg) hc hmaxS htay hε₂ hgrad ℓ (by linarith)
    have hy : |Grid.rep (trait m ℓ) * c| ≤ R := hℓ
    have e1 : ε₂ * (|Grid.rep (trait m ℓ) * c| + δ * c) ≤ ε₂ * (R + δ * c) :=
      mul_le_mul_of_nonneg_left (by linarith) hε₂
    constructor
    · have := h.1; unfold MutSplit.ycoord; linarith
    · have := h.2; unfold MutSplit.ycoord; linarith
  -- Distances to the base point.
  have hyz : |y₀ - z.2| ≤ dz := by
    have : dist y₀ z.2 ≤ dz := by simp only [dz]; rw [Prod.dist_eq]; exact le_max_right _ _
    rwa [Real.dist_eq] at this
  have hlδ : |(l : ℝ) * δ - y₀| ≤ δ := by
    rw [hy₀, show (l : ℝ) * δ - (l * δ + s * δ) = -(s * δ) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    nlinarith
  have hl1δ : |((l + 1 : ℤ) : ℝ) * δ - y₀| ≤ δ := by
    rw [hy₀]; push_cast
    rw [show ((l : ℝ) + 1) * δ - (l * δ + s * δ) = (1 - s) * δ by ring,
      abs_of_nonneg (by nlinarith)]
    nlinarith
  have hdistv : ∀ ℓ, |MutSplit.ycoord K m ℓ| ≤ R →
      dist (trait m (v + ℓ)) (z.2 : Trait) ≤ R / c + 2 * δ + dz ∧
      dist (trait m (v + 1 + ℓ)) (z.2 : Trait) ≤ R / c + 2 * δ + dz := by
    intro ℓ hℓ
    have hrep : |Grid.rep (trait m ℓ)| ≤ R / c := by
      rw [le_div_iff₀ hc]; unfold MutSplit.ycoord at hℓ; rwa [abs_mul, abs_of_pos hc] at hℓ
    constructor
    · rw [← Approx.coe_vertex_add]
      refine (dist_coe_le' _ _).trans ?_
      calc |(l : ℝ) * δ + Grid.rep (trait m ℓ) - z.2|
          ≤ |Grid.rep (trait m ℓ)| + |(l : ℝ) * δ - y₀| + |y₀ - z.2| := by
            rw [show (l : ℝ) * δ + Grid.rep (trait m ℓ) - z.2 = Grid.rep (trait m ℓ) +
              ((l : ℝ) * δ - y₀) + (y₀ - z.2) by ring]
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ R / c + 2 * δ + dz := by linarith
    · rw [← Interp2.idx_add_one, ← Approx.coe_vertex_add]
      refine (dist_coe_le' _ _).trans ?_
      calc |((l + 1 : ℤ) : ℝ) * δ + Grid.rep (trait m ℓ) - z.2|
          ≤ |Grid.rep (trait m ℓ)| + |((l + 1 : ℤ) : ℝ) * δ - y₀| + |y₀ - z.2| := by
            rw [show ((l + 1 : ℤ) : ℝ) * δ + Grid.rep (trait m ℓ) - z.2 = Grid.rep (trait m ℓ) +
              (((l + 1 : ℤ) : ℝ) * δ - y₀) + (y₀ - z.2) by ring]
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ R / c + 2 * δ + dz := by linarith
  set P := p (z.2 : Trait) + Lp * (R / c + 2 * δ + dz)
  have hP0 : 0 ≤ P := add_nonneg (hp _) (mul_nonneg hLp (by positivity))
  have hPle : ∀ x : Trait, dist x (z.2 : Trait) ≤ R / c + 2 * δ + dz → p x ≤ P := fun x hx => by
    have := (abs_le.1 (hpLip x (z.2 : Trait))).2
    nlinarith [mul_le_mul_of_nonneg_left hx hLp]
  set η := |q| * (δ * c) + ε₂ * (R + δ * c) + δ * c * Dg
  set B := (b (z.2 : Trait) - d (z.2 : Trait)) + Lbd * (2 * δ + dz) +
    Real.exp (2 * c * θ + η) * (P * ApproxBounds.RS G q (δ * c) (R + 1)) +
    pbar * (2 * Real.exp L' * ∫ y, TailSum.tailF G L' R y) + (bbar + 2 * dbar + pbar * CR) / N₀
  have hbdv : ∀ x : Trait, dist x (z.2 : Trait) ≤ 2 * δ + dz →
      b x - d x ≤ b (z.2 : Trait) - d (z.2 : Trait) + Lbd * (2 * δ + dz) := fun x hx => by
    have := (abs_le.1 (hbdLip x (z.2 : Trait))).2
    nlinarith [mul_le_mul_of_nonneg_left hx hLbd]
  have hX : LogCount.Lf K m b d p G Yt v ≤ B := by
    have h := ApproxBounds.Lf_le hK hb hd hp hG0 hbb hdb hpb hN0 hR₀ hL' hGr hGl hint hR hh1 hCR
      Yt hn hN hLip (fun i => A i t) hclose v (q := q) (η := η)
      (fun ℓ hℓ => (hcmp ℓ hℓ).1) (P := P) (fun ℓ hℓ => hPle _ (hdistv ℓ hℓ).1) hP0
    have hv : dist (trait m v) (z.2 : Trait) ≤ 2 * δ + dz := by
      rw [show trait m v = (((l : ℝ) * δ : ℝ) : Trait) from Interp2.trait_idx l]
      refine (dist_coe_le' _ _).trans ?_
      calc |(l : ℝ) * δ - z.2| ≤ |(l : ℝ) * δ - y₀| + |y₀ - z.2| := abs_sub_le _ _ _
        _ ≤ 2 * δ + dz := by linarith
    have := hbdv _ hv
    simp only [B]
    linarith
  have hY : LogCount.Lf K m b d p G Yt (v + 1) ≤ B := by
    have h := ApproxBounds.Lf_le hK hb hd hp hG0 hbb hdb hpb hN0 hR₀ hL' hGr hGl hint hR hh1 hCR
      Yt hn hN hLip (fun i => A i t) hclose (v + 1) (q := q) (η := η)
      (fun ℓ hℓ => (hcmp ℓ hℓ).2) (P := P) (fun ℓ hℓ => hPle _ (hdistv ℓ hℓ).2) hP0
    have hv : dist (trait m (v + 1)) (z.2 : Trait) ≤ 2 * δ + dz := by
      rw [← Interp2.idx_add_one,
        show trait m (idx m (l + 1)) = ((((l + 1 : ℤ) : ℝ) * δ : ℝ) : Trait) from
          Interp2.trait_idx (l + 1)]
      refine (dist_coe_le' _ _).trans ?_
      calc |((l + 1 : ℤ) : ℝ) * δ - z.2| ≤ |((l + 1 : ℤ) : ℝ) * δ - y₀| + |y₀ - z.2| :=
            abs_sub_le _ _ _
        _ ≤ 2 * δ + dz := by linarith
    have := hbdv _ hv
    simp only [B]
    linarith
  -- The left time derivative at the maximizer.
  set g : ℝ → ℝ := fun u => interpolate m (fun i => A i u) (y₀ : Trait) - ψ (u, y₀)
  have hg : g = fun u => (1 - s) * A v u + s * A (v + 1) u - ψ (u, y₀) := by
    funext u; simp only [g]; rw [Approx.cell_formula]
  have hgd : HasDerivWithinAt g ((1 - s) * LogCount.Lf K m b d p G Yt v +
      s * LogCount.Lf K m b d p G Yt (v + 1) - fderiv ℝ ψ (t, y₀) (1, 0)) (Iic t) t := by
    rw [hg]
    exact (((hder v).const_mul (1 - s)).add ((hder (v + 1)).const_mul s)).sub
      (ApproxHelp.hasDerivAt_fst hψ t y₀).hasDerivWithinAt
  set τ := ρ₀ - dz
  have hτ : 0 < τ := by
    have : 0 < R / c + 2 * δ := by positivity
    simp only [τ]; linarith
  have hgmax : ∀ u ∈ Icc (t - τ) t, g u ≤ g t := fun u hu => by
    have hin : ((u, y₀) : ℝ × ℝ) ∈ closedBall z r := by
      rw [mem_closedBall]
      refine (dist_pt_le' (t := t)).trans ?_
      have : |u - t| ≤ τ := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      linarith
    exact hmaxj _ hin
  have h0 := ApproxHelp.left_deriv_nonneg hτ hgd hgmax
  have e1 : (1 - s) * LogCount.Lf K m b d p G Yt v ≤ (1 - s) * B :=
    mul_le_mul_of_nonneg_left hX (by linarith)
  have e2 : s * LogCount.Lf K m b d p G Yt (v + 1) ≤ s * B := mul_le_mul_of_nonneg_left hY hs0
  have hsum : (1 - s) * B + s * B = B := by ring
  have : fderiv ℝ ψ (t, y₀) (1, 0) ≤ B := by linarith
  exact this

set_option maxHeartbeats 1000000 in
-- The one-step bound assembles many inequalities; the default heartbeat budget is too small.
/-- **One-step approximate supersolution inequality.** -/
theorem step_super {K : ℕ} (hK : 1 < K) {b d p : Trait → ℝ} {G : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x) (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y)
    {bbar dbar pbar Lp Lbd N₀ L' CR R Dg θ : ℝ} (hbb : ∀ x, b x ≤ bbar)
    (hdb : ∀ x, d x ≤ dbar) (hpb : ∀ x, p x ≤ pbar) (hLp : 0 ≤ Lp) (hLbd : 0 ≤ Lbd)
    (hpLip : ∀ x y, |p x - p y| ≤ Lp * dist x y)
    (hbdLip : ∀ x y, |(b x - d x) - (b y - d y)| ≤ Lbd * dist x y)
    (hN0 : 0 < N₀) (hR : 0 ≤ R) (hfit : R < Real.log K / 2)
    (hCR : ∑ ℓ, Slopes.wt K m G ℓ * Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|)) ≤ CR)
    (A : Fin (m : ℕ) → ℝ → ℝ) (Yt : Population m) (hn : ∀ j, 2 ≤ Yt j) (hN : ∀ j, N₀ ≤ Yt j)
    (hLip : ∀ j ℓ, exponent K (Yt (j + ℓ)) - exponent K (Yt j) ≤ L' * |Grid.rep (trait m ℓ)|)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {z : ℝ × ℝ} {r ρ ε₂ q : ℝ}
    (hε : ∀ ξ ∈ ball z ρ, |fderiv ℝ ψ ξ (0, 1) - q| ≤ ε₂) (hε₂ : 0 ≤ ε₂) {zj : ℝ × ℝ}
    (hroom : dist zj z + (R / Real.log K + 2 * spacing m) < min ρ r)
    (hminj : ∀ y ∈ closedBall z r, surf m A zj - ψ zj ≤ surf m A y - ψ y)
    (hder : ∀ i, HasDerivWithinAt (A i) (LogCount.Lf K m b d p G Yt i) (Iic zj.1) zj.1)
    (hclose : ∀ i, |exponent K (Yt i) - A i zj.1| ≤ θ)
    (hgrad : ∀ i, |A (i + 1) zj.1 - A i zj.1| ≤ spacing m * Dg) :
    (b (z.2 : Trait) - d (z.2 : Trait)) - Lbd * (2 * spacing m + dist zj z) +
      Real.exp (-(2 * Real.log K * θ) - (|q| * (spacing m * Real.log K) +
        ε₂ * (R + spacing m * Real.log K) + spacing m * Real.log K * Dg)) *
        ((p (z.2 : Trait) - Lp * (R / Real.log K + 2 * spacing m + dist zj z)) *
          ApproxBounds.RS G q (spacing m * Real.log K) R) -
      (bbar + 2 * dbar + pbar * CR) / N₀ ≤ fderiv ℝ ψ zj (1, 0) := by
  obtain ⟨t, y₀⟩ := zj
  set c := Real.log K with hcdef
  have hc : 0 < c := Real.log_pos (by exact_mod_cast hK)
  set δ := spacing m with hδdef
  have hδ : 0 < δ := by rw [hδdef]; unfold spacing; positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
  have hmδ : (m : ℝ) * δ = 1 := by rw [hδdef]; unfold spacing; field_simp
  set ρ₀ := min ρ r
  set dz := dist ((t, y₀) : ℝ × ℝ) z
  have hdz0 : 0 ≤ dz := dist_nonneg
  have hRc : 0 ≤ R / c := div_nonneg (by linarith) hc.le
  set l := ⌊y₀ * m⌋
  set v := idx m l
  set s := y₀ * m - l with hs
  have hs0 : 0 ≤ s := sub_nonneg.2 (Int.floor_le _)
  have hs1 : s < 1 := by have := Int.lt_floor_add_one (y₀ * m); simp only [hs]; linarith
  have hy₀ : y₀ = l * δ + s * δ := by
    have : y₀ = y₀ * m * δ := by rw [mul_assoc, hmδ, mul_one]
    rw [this, show y₀ * m = l + s by simp only [hs]; ring]; ring
  -- Points near `(t, y₀)` stay in the ball.
  have hnear : ∀ y, |y - y₀| ≤ R / c + δ → ((t, y) : ℝ × ℝ) ∈ ball z ρ₀ := fun y hy => by
    rw [mem_ball]
    exact lt_of_le_of_lt dist_pt_le (by linarith)
  have hρ₀r : ρ₀ ≤ r := min_le_right _ _
  have hρ₀ρ : ρ₀ ≤ ρ := min_le_left _ _
  have hminS : ∀ y, |y - y₀| ≤ R / c + δ → interpolate m (fun i => A i t) (y₀ : Trait) -
      ψ (t, y₀) ≤ interpolate m (fun i => A i t) (y : Trait) - ψ (t, y) := fun y hy =>
    hminj (t, y) (mem_closedBall.2 ((mem_ball.1 (hnear y hy)).le.trans hρ₀r))
  have htay : ∀ y, |y - y₀| ≤ R / c + δ → q * (y - y₀) - ε₂ * |y - y₀| ≤
      ψ (t, y) - ψ (t, y₀) := fun y hy => by
    have h0 : |y₀ - y₀| ≤ R / c + δ := by simp only [sub_self, abs_zero]; positivity
    have := ApproxHelp.abs_sub_sub_le hψ hε (ball_subset_ball hρ₀ρ (hnear y₀ h0))
      (ball_subset_ball hρ₀ρ (hnear y hy))
    linarith [(abs_le.1 this).1]
  -- Vertex comparisons.
  have hcmp : ∀ ℓ, |MutSplit.ycoord K m ℓ| ≤ R →
      q * MutSplit.ycoord K m ℓ - (|q| * (δ * c) + ε₂ * (R + δ * c) + δ * c * Dg) ≤
        c * (A (v + ℓ) t - A v t) ∧
      q * MutSplit.ycoord K m ℓ - (|q| * (δ * c) + ε₂ * (R + δ * c) + δ * c * Dg) ≤
        c * (A (v + 1 + ℓ) t - A (v + 1) t) := by
    intro ℓ hℓ
    have hrep : |Grid.rep (trait m ℓ)| ≤ R / c := by
      rw [le_div_iff₀ hc]; unfold MutSplit.ycoord at hℓ; rwa [abs_mul, abs_of_pos hc] at hℓ
    have h := Approx.vertex_ge (A := fun i => A i t) (φ := fun y => ψ (t, y)) (y₀ := y₀)
      (ρ := R / c + δ) (q := q) (ε := ε₂) (Dg := Dg) hc hminS htay hε₂ hgrad ℓ (by linarith)
    have hy : |Grid.rep (trait m ℓ) * c| ≤ R := hℓ
    have e1 : ε₂ * (|Grid.rep (trait m ℓ) * c| + δ * c) ≤ ε₂ * (R + δ * c) :=
      mul_le_mul_of_nonneg_left (by linarith) hε₂
    constructor
    · have := h.1; unfold MutSplit.ycoord; linarith
    · have := h.2; unfold MutSplit.ycoord; linarith
  -- Distances to the base point.
  have hyz : |y₀ - z.2| ≤ dz := by
    have : dist y₀ z.2 ≤ dz := by simp only [dz]; rw [Prod.dist_eq]; exact le_max_right _ _
    rwa [Real.dist_eq] at this
  have hlδ : |(l : ℝ) * δ - y₀| ≤ δ := by
    rw [hy₀, show (l : ℝ) * δ - (l * δ + s * δ) = -(s * δ) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    nlinarith
  have hl1δ : |((l + 1 : ℤ) : ℝ) * δ - y₀| ≤ δ := by
    rw [hy₀]; push_cast
    rw [show ((l : ℝ) + 1) * δ - (l * δ + s * δ) = (1 - s) * δ by ring,
      abs_of_nonneg (by nlinarith)]
    nlinarith
  have hdistv : ∀ ℓ, |MutSplit.ycoord K m ℓ| ≤ R →
      dist (trait m (v + ℓ)) (z.2 : Trait) ≤ R / c + 2 * δ + dz ∧
      dist (trait m (v + 1 + ℓ)) (z.2 : Trait) ≤ R / c + 2 * δ + dz := by
    intro ℓ hℓ
    have hrep : |Grid.rep (trait m ℓ)| ≤ R / c := by
      rw [le_div_iff₀ hc]; unfold MutSplit.ycoord at hℓ; rwa [abs_mul, abs_of_pos hc] at hℓ
    constructor
    · rw [← Approx.coe_vertex_add]
      refine (dist_coe_le' _ _).trans ?_
      calc |(l : ℝ) * δ + Grid.rep (trait m ℓ) - z.2|
          ≤ |Grid.rep (trait m ℓ)| + |(l : ℝ) * δ - y₀| + |y₀ - z.2| := by
            rw [show (l : ℝ) * δ + Grid.rep (trait m ℓ) - z.2 = Grid.rep (trait m ℓ) +
              ((l : ℝ) * δ - y₀) + (y₀ - z.2) by ring]
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ R / c + 2 * δ + dz := by linarith
    · rw [← Interp2.idx_add_one, ← Approx.coe_vertex_add]
      refine (dist_coe_le' _ _).trans ?_
      calc |((l + 1 : ℤ) : ℝ) * δ + Grid.rep (trait m ℓ) - z.2|
          ≤ |Grid.rep (trait m ℓ)| + |((l + 1 : ℤ) : ℝ) * δ - y₀| + |y₀ - z.2| := by
            rw [show ((l + 1 : ℤ) : ℝ) * δ + Grid.rep (trait m ℓ) - z.2 = Grid.rep (trait m ℓ) +
              (((l + 1 : ℤ) : ℝ) * δ - y₀) + (y₀ - z.2) by ring]
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ R / c + 2 * δ + dz := by linarith
  set P := p (z.2 : Trait) - Lp * (R / c + 2 * δ + dz)
  have hPle : ∀ x : Trait, dist x (z.2 : Trait) ≤ R / c + 2 * δ + dz → P ≤ p x := fun x hx => by
    have := (abs_le.1 (hpLip x (z.2 : Trait))).1
    nlinarith [mul_le_mul_of_nonneg_left hx hLp]
  set η := |q| * (δ * c) + ε₂ * (R + δ * c) + δ * c * Dg
  set B := (b (z.2 : Trait) - d (z.2 : Trait)) - Lbd * (2 * δ + dz) +
    Real.exp (-(2 * c * θ) - η) * (P * ApproxBounds.RS G q (δ * c) R) -
    (bbar + 2 * dbar + pbar * CR) / N₀
  have hbdv : ∀ x : Trait, dist x (z.2 : Trait) ≤ 2 * δ + dz →
      b (z.2 : Trait) - d (z.2 : Trait) - Lbd * (2 * δ + dz) ≤ b x - d x := fun x hx => by
    have := (abs_le.1 (hbdLip x (z.2 : Trait))).1
    nlinarith [mul_le_mul_of_nonneg_left hx hLbd]
  have hX : B ≤ LogCount.Lf K m b d p G Yt v := by
    have h := ApproxBounds.Lf_ge hK hb hd hp hG0 hbb hdb hpb hN0 hCR hfit
      Yt hn hN hLip (fun i => A i t) hclose v (q := q) (η := η)
      (fun ℓ hℓ => (hcmp ℓ hℓ).1) (P := P) (fun ℓ hℓ => hPle _ (hdistv ℓ hℓ).1)
    have hv : dist (trait m v) (z.2 : Trait) ≤ 2 * δ + dz := by
      rw [show trait m v = (((l : ℝ) * δ : ℝ) : Trait) from Interp2.trait_idx l]
      refine (dist_coe_le' _ _).trans ?_
      calc |(l : ℝ) * δ - z.2| ≤ |(l : ℝ) * δ - y₀| + |y₀ - z.2| := abs_sub_le _ _ _
        _ ≤ 2 * δ + dz := by linarith
    have := hbdv _ hv
    simp only [B]
    linarith
  have hY : B ≤ LogCount.Lf K m b d p G Yt (v + 1) := by
    have h := ApproxBounds.Lf_ge hK hb hd hp hG0 hbb hdb hpb hN0 hCR hfit
      Yt hn hN hLip (fun i => A i t) hclose (v + 1) (q := q) (η := η)
      (fun ℓ hℓ => (hcmp ℓ hℓ).2) (P := P) (fun ℓ hℓ => hPle _ (hdistv ℓ hℓ).2)
    have hv : dist (trait m (v + 1)) (z.2 : Trait) ≤ 2 * δ + dz := by
      rw [← Interp2.idx_add_one,
        show trait m (idx m (l + 1)) = ((((l + 1 : ℤ) : ℝ) * δ : ℝ) : Trait) from
          Interp2.trait_idx (l + 1)]
      refine (dist_coe_le' _ _).trans ?_
      calc |((l + 1 : ℤ) : ℝ) * δ - z.2| ≤ |((l + 1 : ℤ) : ℝ) * δ - y₀| + |y₀ - z.2| :=
            abs_sub_le _ _ _
        _ ≤ 2 * δ + dz := by linarith
    have := hbdv _ hv
    simp only [B]
    linarith
  -- The left time derivative at the maximizer.
  set g : ℝ → ℝ := fun u => interpolate m (fun i => A i u) (y₀ : Trait) - ψ (u, y₀)
  have hg : g = fun u => (1 - s) * A v u + s * A (v + 1) u - ψ (u, y₀) := by
    funext u; simp only [g]; rw [Approx.cell_formula]
  have hgd : HasDerivWithinAt g ((1 - s) * LogCount.Lf K m b d p G Yt v +
      s * LogCount.Lf K m b d p G Yt (v + 1) - fderiv ℝ ψ (t, y₀) (1, 0)) (Iic t) t := by
    rw [hg]
    exact (((hder v).const_mul (1 - s)).add ((hder (v + 1)).const_mul s)).sub
      (ApproxHelp.hasDerivAt_fst hψ t y₀).hasDerivWithinAt
  set τ := ρ₀ - dz
  have hτ : 0 < τ := by
    have : 0 < R / c + 2 * δ := by positivity
    simp only [τ]; linarith
  have hgmax : ∀ u ∈ Icc (t - τ) t, (fun u => -g u) u ≤ (fun u => -g u) t := fun u hu => by
    have hin : ((u, y₀) : ℝ × ℝ) ∈ closedBall z r := by
      rw [mem_closedBall]
      refine (dist_pt_le' (t := t)).trans ?_
      have : |u - t| ≤ τ := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      linarith
    have := hminj _ hin
    simp only [g, surf] at this ⊢
    linarith
  have h0 := ApproxHelp.left_deriv_nonneg hτ hgd.neg hgmax
  have e1 : (1 - s) * B ≤ (1 - s) * LogCount.Lf K m b d p G Yt v :=
    mul_le_mul_of_nonneg_left hX (by linarith)
  have e2 : s * B ≤ s * LogCount.Lf K m b d p G Yt (v + 1) := mul_le_mul_of_nonneg_left hY hs0
  have hsum : (1 - s) * B + s * B = B := by ring
  have : B ≤ fderiv ℝ ψ (t, y₀) (1, 0) := by linarith
  exact this

end ApproxStep

end WantedExt.Biology.HamiltonJacobiLimitWanted
