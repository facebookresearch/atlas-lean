/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.ApproxStep

/-!
# The approximate inequalities in the limit

Draft. Along a sequence of compensator surfaces with the one-step bounds, every limit of
maximizers (minimizers) of `surf - ψ` satisfies the sub- (super-) solution inequality
`ψ_t ≤ b - d + p ∫ G(h) e^{h ψ_x}` (resp. `≥`).
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology Metric MeasureTheory

namespace ApproxLimit

/-- `δ_j → 0` from `h_j → 0` and `c_j → ∞`. -/
theorem tendsto_spacing {m : ℕ → ℕ+} {K : ℕ → ℕ}
    (hh : Tendsto (fun j => spacing (m j) * Real.log (K j)) atTop (𝓝 0))
    (hc : Tendsto (fun j => Real.log (K j)) atTop atTop) :
    Tendsto (fun j => spacing (m j)) atTop (𝓝 0) := by
  have hev : ∀ᶠ j in atTop, 1 ≤ Real.log (K j) := hc.eventually_ge_atTop 1
  refine squeeze_zero' (Eventually.of_forall fun j => by unfold spacing; positivity)
    (hev.mono fun j hj => ?_) hh
  have : 0 < spacing (m j) := by unfold spacing; positivity
  nlinarith

/-- The error term `Eb_j → 0`. -/
theorem tendsto_Eb {N₀ CR : ℕ → ℝ} {C₀ pbar CRb : ℝ} (hC₀ : 0 ≤ C₀) (hpbar : 0 ≤ pbar)
    (hCR0 : ∀ j, 0 ≤ CR j) (hCRb : ∀ j, CR j ≤ CRb) (hN0 : ∀ j, 0 < N₀ j)
    (hN : Tendsto N₀ atTop atTop) :
    Tendsto (fun j => (C₀ + pbar * CR j) / N₀ j) atTop (𝓝 0) := by
  have hb : Tendsto (fun j => (C₀ + pbar * CRb) / N₀ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  refine squeeze_zero (fun j => div_nonneg (add_nonneg hC₀ (mul_nonneg hpbar (hCR0 j)))
    (hN0 j).le) (fun j => ?_) hb
  exact div_le_div_of_nonneg_right (by nlinarith [hCRb j]) (hN0 j).le

section Seq

variable {T : ℝ} {b d p : Trait → ℝ} {G : ℝ → ℝ}
  {bbar dbar pbar Lp Lbd L' R₀ Dg CRb : ℝ}
  {K : ℕ → ℕ} {m : ℕ → ℕ+} {A : ∀ j, Fin (m j) → ℝ → ℝ} {Y : ∀ j, ℝ → Population (m j)}
  {θ N₀ CR : ℕ → ℝ}

/-- The common hypotheses on the sequence of compensator surfaces. -/
structure Hyp (T : ℝ) (b d p : Trait → ℝ) (G : ℝ → ℝ) (bbar dbar pbar Lp Lbd L' R₀ Dg CRb : ℝ)
    (K : ℕ → ℕ) (m : ℕ → ℕ+) (A : ∀ j, Fin (m j) → ℝ → ℝ) (Y : ∀ j, ℝ → Population (m j))
    (θ N₀ CR : ℕ → ℝ) : Prop where
  hb : ∀ x, 0 ≤ b x
  hd : ∀ x, 0 ≤ d x
  hp : ∀ x, 0 ≤ p x
  hG0 : ∀ y, 0 ≤ G y
  hGc : Continuous G
  hbb : ∀ x, b x ≤ bbar
  hdb : ∀ x, d x ≤ dbar
  hpb : ∀ x, p x ≤ pbar
  hLp : 0 ≤ Lp
  hLbd : 0 ≤ Lbd
  hpLip : ∀ x y, |p x - p y| ≤ Lp * dist x y
  hbdLip : ∀ x y, |(b x - d x) - (b y - d y)| ≤ Lbd * dist x y
  hR₀ : 0 ≤ R₀
  hL' : 0 ≤ L'
  hGr : AntitoneOn G (Ici R₀)
  hGl : MonotoneOn G (Iic (-R₀))
  hint : Integrable fun y => G y * Real.exp (L' * |y|)
  hK : ∀ j, 1 < K j
  hN0 : ∀ j, 0 < N₀ j
  hθ0 : ∀ j, 0 ≤ θ j
  hCR : ∀ j, ∑ ℓ, Slopes.wt (K j) (m j) G ℓ *
    Real.exp (Real.log (K j) * (L' * |Grid.rep (trait (m j) ℓ)|)) ≤ CR j
  hCRb : ∀ j, CR j ≤ CRb
  hder : ∀ j, ∀ t ∈ Ioo 0 T, ∀ i,
    HasDerivWithinAt (A j i) (LogCount.Lf (K j) (m j) b d p G (Y j t) i) (Iic t) t
  hclose : ∀ j, ∀ t ∈ Ioo 0 T, ∀ i, |exponent (K j) (Y j t i) - A j i t| ≤ θ j
  hgrad : ∀ j, ∀ t ∈ Ioo 0 T, ∀ i, |A j (i + 1) t - A j i t| ≤ spacing (m j) * Dg
  hn2 : ∀ j, ∀ t ∈ Ioo 0 T, ∀ i, 2 ≤ Y j t i
  hnN : ∀ j, ∀ t ∈ Ioo 0 T, ∀ i, N₀ j ≤ Y j t i
  hLip : ∀ j, ∀ t ∈ Ioo 0 T, ∀ i ℓ, exponent (K j) (Y j t (i + ℓ)) - exponent (K j) (Y j t i) ≤
    L' * |Grid.rep (trait (m j) ℓ)|
  hcθ : Tendsto (fun j => Real.log (K j) * θ j) atTop (𝓝 0)
  hh : Tendsto (fun j => spacing (m j) * Real.log (K j)) atTop (𝓝 0)
  hc : Tendsto (fun j => Real.log (K j)) atTop atTop
  hN : Tendsto N₀ atTop atTop

/-- **The subsolution bound for fixed window and tolerance.** -/
theorem key_sub (H : Hyp T b d p G bbar dbar pbar Lp Lbd L' R₀ Dg CRb K m A Y θ N₀ CR)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {z : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall z r ⊆ {z : ℝ × ℝ | z.1 ∈ Ioo 0 T}) {zs : ℕ → ℝ × ℝ}
    (hzs : Tendsto zs atTop (𝓝 z))
    (hev : ∀ᶠ j in atTop, zs j ∈ ball z r ∧ ∀ y ∈ closedBall z r,
      ApproxStep.surf (m j) (A j) y - ψ y ≤ ApproxStep.surf (m j) (A j) (zs j) - ψ (zs j))
    {R ε₂ : ℝ} (hR : R₀ + 1 ≤ R) (hε₂ : 0 < ε₂) :
    fderiv ℝ ψ z (1, 0) ≤ (b (z.2 : Trait) - d (z.2 : Trait)) +
      Real.exp (ε₂ * R) * (p (z.2 : Trait) *
        ∫ y in (-(R + 1))..(R + 1), G y * Real.exp (fderiv ℝ ψ z (0, 1) * y)) +
      pbar * (2 * Real.exp L' * ∫ y, TailSum.tailF G L' R y) := by
  set q := fderiv ℝ ψ z (0, 1)
  have hcx : Continuous fun ξ => fderiv ℝ ψ ξ (0, 1) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hct : Continuous fun ξ => fderiv ℝ ψ ξ (1, 0) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨ρ, hρ, hρε⟩ := Metric.continuousAt_iff.1 hcx.continuousAt ε₂ hε₂
  have hε : ∀ ξ ∈ ball z ρ, |fderiv ℝ ψ ξ (0, 1) - q| ≤ ε₂ := fun ξ hξ => by
    have := hρε (mem_ball.1 hξ); rw [Real.dist_eq] at this; exact this.le
  have hδ := tendsto_spacing H.hh H.hc
  have hdist : Tendsto (fun j => dist (zs j) z) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hzs
  have hRc : Tendsto (fun j => R / Real.log (K j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop H.hc
  have hpos : ∀ j, 0 < spacing (m j) * Real.log (K j) := fun j =>
    mul_pos (by unfold spacing; positivity) (Real.log_pos (by exact_mod_cast H.hK j))
  have hRS := ApproxBounds.tendsto_RS H.hGc q (R := R + 1) (by linarith [H.hR₀]) hpos H.hh
  have hEb := tendsto_Eb (C₀ := bbar + 2 * dbar) (pbar := pbar) (CRb := CRb)
    (by linarith [(H.hb 0).trans (H.hbb 0), (H.hd 0).trans (H.hdb 0)])
    ((H.hp 0).trans (H.hpb 0))
    (fun j => (Finset.sum_nonneg fun ℓ _ => mul_nonneg (Slopes.wt_nonneg (H.hK j).le H.hG0 ℓ)
      (Real.exp_pos _).le).trans (H.hCR j)) H.hCRb H.hN0 H.hN
  -- The bound sequence.
  set B : ℕ → ℝ := fun j => (b (z.2 : Trait) - d (z.2 : Trait)) +
    Lbd * (2 * spacing (m j) + dist (zs j) z) +
    Real.exp (2 * Real.log (K j) * θ j + (|q| * (spacing (m j) * Real.log (K j)) +
      ε₂ * (R + spacing (m j) * Real.log (K j)) + spacing (m j) * Real.log (K j) * Dg)) *
      ((p (z.2 : Trait) + Lp * (R / Real.log (K j) + 2 * spacing (m j) + dist (zs j) z)) *
        ApproxBounds.RS G q (spacing (m j) * Real.log (K j)) (R + 1)) +
    pbar * (2 * Real.exp L' * ∫ y, TailSum.tailF G L' R y) +
    (bbar + 2 * dbar + pbar * CR j) / N₀ j
  have hroom0 : Tendsto (fun j => dist (zs j) z + (R / Real.log (K j) + 2 * spacing (m j)))
      atTop (𝓝 0) := by
    simpa using hdist.add (hRc.add (hδ.const_mul 2))
  have hineq : ∀ᶠ j in atTop, fderiv ℝ ψ (zs j) (1, 0) ≤ B j := by
    have e1 := (tendsto_order.1 hroom0).2 (min ρ r) (lt_min hρ hr)
    have e2 := (tendsto_order.1 H.hh).2 1 one_pos
    filter_upwards [hev, e1, e2] with j ⟨hjb, hjmax⟩ hroom hh1
    have ht : (zs j).1 ∈ Ioo 0 T := hball (ball_subset_closedBall hjb)
    exact ApproxStep.step_sub (H.hK j) H.hb H.hd H.hp H.hG0 H.hbb H.hdb H.hpb H.hLp H.hLbd
      H.hpLip H.hbdLip (H.hN0 j) H.hR₀ H.hL' H.hGr H.hGl H.hint hR hh1.le (H.hCR j) (A j)
      (Y j (zs j).1) (H.hn2 j _ ht) (H.hnN j _ ht) (H.hLip j _ ht) hψ hε hε₂.le hroom hjmax
      (H.hder j _ ht) (H.hclose j _ ht) (H.hgrad j _ ht)
  have hcθ2 : Tendsto (fun j => 2 * Real.log (K j) * θ j) atTop (𝓝 0) := by
    simpa [mul_assoc] using H.hcθ.const_mul 2
  have hη : Tendsto (fun j => |q| * (spacing (m j) * Real.log (K j)) +
      ε₂ * (R + spacing (m j) * Real.log (K j)) + spacing (m j) * Real.log (K j) * Dg)
      atTop (𝓝 (ε₂ * R)) := by
    have := ((H.hh.const_mul |q|).add (((tendsto_const_nhds (x := R)).add H.hh).const_mul
      ε₂)).add (H.hh.mul_const Dg)
    simpa using this
  have hB : Tendsto B atTop (𝓝 ((b (z.2 : Trait) - d (z.2 : Trait)) + Lbd * (2 * 0 + 0) +
      Real.exp (0 + ε₂ * R) * ((p (z.2 : Trait) + Lp * (0 + 2 * 0 + 0)) *
        ∫ y in (-(R + 1))..(R + 1), G y * Real.exp (q * y)) +
      pbar * (2 * Real.exp L' * ∫ y, TailSum.tailF G L' R y) + 0)) := by
    refine ((((tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((hδ.const_mul 2).add hdist))).add ((Real.continuous_exp.tendsto _).comp
        (hcθ2.add hη) |>.mul ((tendsto_const_nhds.add (tendsto_const_nhds.mul
          ((hRc.add (hδ.const_mul 2)).add hdist))).mul hRS))).add tendsto_const_nhds).add hEb)
  have hD : Tendsto (fun j => fderiv ℝ ψ (zs j) (1, 0)) atTop (𝓝 (fderiv ℝ ψ z (1, 0))) :=
    (hct.tendsto z).comp hzs
  have := le_of_tendsto_of_tendsto hD hB hineq
  have hint_eq : ∫ y in (-(R + 1))..(R + 1), G y * Real.exp (q * y) =
      ∫ y in (-(R + 1))..(R + 1), G y * Real.exp (q * y) := rfl
  simp only [mul_zero, add_zero, zero_add] at this
  exact this

theorem integrable_exp_mul {G : ℝ → ℝ} (hG0 : ∀ y, 0 ≤ G y) (hGc : Continuous G)
    (hmom : ∀ a : ℝ, 0 ≤ a → Integrable fun h => G h * Real.exp (a * |h|)) (q : ℝ) :
    Integrable fun h => G h * Real.exp (h * q) := by
  refine (hmom |q| (abs_nonneg q)).mono' (by fun_prop) (Eventually.of_forall fun h => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG0 h) (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hG0 h)
  calc h * q ≤ |h * q| := le_abs_self _
    _ = |q| * |h| := by rw [abs_mul, mul_comm]

/-- **The approximate subsolution inequality.** -/
theorem approx_sub (H : Hyp T b d p G bbar dbar pbar Lp Lbd L' R₀ Dg CRb K m A Y θ N₀ CR)
    (hmom : ∀ a : ℝ, 0 ≤ a → Integrable fun h => G h * Real.exp (a * |h|))
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {z : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall z r ⊆ {z : ℝ × ℝ | z.1 ∈ Ioo 0 T}) {zs : ℕ → ℝ × ℝ}
    (hzs : Tendsto zs atTop (𝓝 z))
    (hev : ∀ᶠ j in atTop, zs j ∈ ball z r ∧ ∀ y ∈ closedBall z r,
      ApproxStep.surf (m j) (A j) y - ψ y ≤ ApproxStep.surf (m j) (A j) (zs j) - ψ (zs j)) :
    fderiv ℝ ψ z (1, 0) ≤ b (z.2 : Trait) - d (z.2 : Trait) +
      p (z.2 : Trait) * ∫ h, G h * Real.exp (h * fderiv ℝ ψ z (0, 1)) := by
  set q := fderiv ℝ ψ z (0, 1)
  set I := ∫ h, G h * Real.exp (h * q)
  have hI := integrable_exp_mul H.hG0 H.hGc hmom q
  have hp0 := H.hp (z.2 : Trait)
  have hpbar : 0 ≤ pbar := (H.hp 0).trans (H.hpb 0)
  -- For each window: let the tolerance go to zero.
  have hR : ∀ R, R₀ + 1 ≤ R → fderiv ℝ ψ z (1, 0) ≤ b (z.2 : Trait) - d (z.2 : Trait) +
      p (z.2 : Trait) * I + pbar * (2 * Real.exp L' * ∫ y, TailSum.tailF G L' R y) := by
    intro R hR
    set J := ∫ y in (-(R + 1))..(R + 1), G y * Real.exp (q * y)
    have hJI : J ≤ I := by
      have hle : -(R + 1) ≤ R + 1 := by linarith [H.hR₀]
      simp only [J]
      rw [intervalIntegral.integral_of_le hle]
      have : ∫ y in Ioc (-(R + 1)) (R + 1), G y * Real.exp (q * y) =
          ∫ y in Ioc (-(R + 1)) (R + 1), G y * Real.exp (y * q) := by
        congr 1; funext y; rw [mul_comm q y]
      rw [this]
      exact setIntegral_le_integral hI (Eventually.of_forall fun y =>
        mul_nonneg (H.hG0 y) (Real.exp_pos _).le)
    have hlim : Tendsto (fun ε₂ : ℝ => (b (z.2 : Trait) - d (z.2 : Trait)) +
        Real.exp (ε₂ * R) * (p (z.2 : Trait) * J) +
        pbar * (2 * Real.exp L' * ∫ y, TailSum.tailF G L' R y)) (𝓝[>] 0)
        (𝓝 ((b (z.2 : Trait) - d (z.2 : Trait)) + Real.exp (0 * R) * (p (z.2 : Trait) * J) +
          pbar * (2 * Real.exp L' * ∫ y, TailSum.tailF G L' R y))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact ((continuous_const.add ((Real.continuous_exp.comp (continuous_id.mul
        continuous_const)).mul continuous_const)).add continuous_const).tendsto 0
    have hle := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε₂ hε₂ =>
      key_sub H hψ hr hball hzs hev hR hε₂)
    rw [zero_mul, Real.exp_zero, one_mul] at hle
    have := mul_le_mul_of_nonneg_left hJI hp0
    linarith
  -- Let the window grow.
  have htail := TailSum.tendsto_integral_tailF H.hG0 H.hint
  have hlim : Tendsto (fun R : ℝ => b (z.2 : Trait) - d (z.2 : Trait) + p (z.2 : Trait) * I +
      pbar * (2 * Real.exp L' * ∫ y, TailSum.tailF G L' R y)) atTop
      (𝓝 (b (z.2 : Trait) - d (z.2 : Trait) + p (z.2 : Trait) * I +
        pbar * (2 * Real.exp L' * 0))) :=
    tendsto_const_nhds.add ((htail.const_mul _).const_mul _)
  have := ge_of_tendsto hlim ((eventually_ge_atTop (R₀ + 1)).mono fun R hR' => hR R hR')
  simpa using this

/-- **The supersolution bound for fixed window and tolerance.** -/
theorem key_super (H : Hyp T b d p G bbar dbar pbar Lp Lbd L' R₀ Dg CRb K m A Y θ N₀ CR)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {z : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall z r ⊆ {z : ℝ × ℝ | z.1 ∈ Ioo 0 T}) {zs : ℕ → ℝ × ℝ}
    (hzs : Tendsto zs atTop (𝓝 z))
    (hev : ∀ᶠ j in atTop, zs j ∈ ball z r ∧ ∀ y ∈ closedBall z r,
      ApproxStep.surf (m j) (A j) (zs j) - ψ (zs j) ≤ ApproxStep.surf (m j) (A j) y - ψ y)
    {R ε₂ : ℝ} (hR : 0 < R) (hε₂ : 0 < ε₂) :
    (b (z.2 : Trait) - d (z.2 : Trait)) + Real.exp (-(ε₂ * R)) * (p (z.2 : Trait) *
        ∫ y in (-R)..R, G y * Real.exp (fderiv ℝ ψ z (0, 1) * y)) ≤ fderiv ℝ ψ z (1, 0) := by
  set q := fderiv ℝ ψ z (0, 1)
  have hcx : Continuous fun ξ => fderiv ℝ ψ ξ (0, 1) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hct : Continuous fun ξ => fderiv ℝ ψ ξ (1, 0) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨ρ, hρ, hρε⟩ := Metric.continuousAt_iff.1 hcx.continuousAt ε₂ hε₂
  have hε : ∀ ξ ∈ ball z ρ, |fderiv ℝ ψ ξ (0, 1) - q| ≤ ε₂ := fun ξ hξ => by
    have := hρε (mem_ball.1 hξ); rw [Real.dist_eq] at this; exact this.le
  have hδ := tendsto_spacing H.hh H.hc
  have hdist : Tendsto (fun j => dist (zs j) z) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hzs
  have hRc : Tendsto (fun j => R / Real.log (K j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop H.hc
  have hpos : ∀ j, 0 < spacing (m j) * Real.log (K j) := fun j =>
    mul_pos (by unfold spacing; positivity) (Real.log_pos (by exact_mod_cast H.hK j))
  have hRS := ApproxBounds.tendsto_RS H.hGc q (R := R) hR.le hpos H.hh
  have hEb := tendsto_Eb (C₀ := bbar + 2 * dbar) (pbar := pbar) (CRb := CRb)
    (by linarith [(H.hb 0).trans (H.hbb 0), (H.hd 0).trans (H.hdb 0)])
    ((H.hp 0).trans (H.hpb 0))
    (fun j => (Finset.sum_nonneg fun ℓ _ => mul_nonneg (Slopes.wt_nonneg (H.hK j).le H.hG0 ℓ)
      (Real.exp_pos _).le).trans (H.hCR j)) H.hCRb H.hN0 H.hN
  set B : ℕ → ℝ := fun j => (b (z.2 : Trait) - d (z.2 : Trait)) -
    Lbd * (2 * spacing (m j) + dist (zs j) z) +
    Real.exp (-(2 * Real.log (K j) * θ j) - (|q| * (spacing (m j) * Real.log (K j)) +
      ε₂ * (R + spacing (m j) * Real.log (K j)) + spacing (m j) * Real.log (K j) * Dg)) *
      ((p (z.2 : Trait) - Lp * (R / Real.log (K j) + 2 * spacing (m j) + dist (zs j) z)) *
        ApproxBounds.RS G q (spacing (m j) * Real.log (K j)) R) -
    (bbar + 2 * dbar + pbar * CR j) / N₀ j
  have hroom0 : Tendsto (fun j => dist (zs j) z + (R / Real.log (K j) + 2 * spacing (m j)))
      atTop (𝓝 0) := by
    simpa using hdist.add (hRc.add (hδ.const_mul 2))
  have hineq : ∀ᶠ j in atTop, B j ≤ fderiv ℝ ψ (zs j) (1, 0) := by
    have e1 := (tendsto_order.1 hroom0).2 (min ρ r) (lt_min hρ hr)
    have e3 := H.hc.eventually_gt_atTop (2 * R)
    filter_upwards [hev, e1, e3] with j ⟨hjb, hjmin⟩ hroom hfit
    have ht : (zs j).1 ∈ Ioo 0 T := hball (ball_subset_closedBall hjb)
    exact ApproxStep.step_super (H.hK j) H.hb H.hd H.hp H.hG0 H.hbb H.hdb H.hpb H.hLp H.hLbd
      H.hpLip H.hbdLip (H.hN0 j) hR.le (by linarith) (H.hCR j) (A j)
      (Y j (zs j).1) (H.hn2 j _ ht) (H.hnN j _ ht) (H.hLip j _ ht) hψ hε hε₂.le hroom hjmin
      (H.hder j _ ht) (H.hclose j _ ht) (H.hgrad j _ ht)
  have hcθ2 : Tendsto (fun j => 2 * Real.log (K j) * θ j) atTop (𝓝 0) := by
    simpa [mul_assoc] using H.hcθ.const_mul 2
  have hη : Tendsto (fun j => |q| * (spacing (m j) * Real.log (K j)) +
      ε₂ * (R + spacing (m j) * Real.log (K j)) + spacing (m j) * Real.log (K j) * Dg)
      atTop (𝓝 (ε₂ * R)) := by
    have := ((H.hh.const_mul |q|).add (((tendsto_const_nhds (x := R)).add H.hh).const_mul
      ε₂)).add (H.hh.mul_const Dg)
    simpa using this
  have hB : Tendsto B atTop (𝓝 ((b (z.2 : Trait) - d (z.2 : Trait)) - Lbd * (2 * 0 + 0) +
      Real.exp (-0 - ε₂ * R) * ((p (z.2 : Trait) - Lp * (0 + 2 * 0 + 0)) *
        ∫ y in (-R)..R, G y * Real.exp (q * y)) - 0)) := by
    refine (((tendsto_const_nhds.sub (tendsto_const_nhds.mul
      ((hδ.const_mul 2).add hdist))).add ((Real.continuous_exp.tendsto _).comp
        (hcθ2.neg.sub hη) |>.mul ((tendsto_const_nhds.sub (tendsto_const_nhds.mul
          ((hRc.add (hδ.const_mul 2)).add hdist))).mul hRS))).sub hEb)
  have hD : Tendsto (fun j => fderiv ℝ ψ (zs j) (1, 0)) atTop (𝓝 (fderiv ℝ ψ z (1, 0))) :=
    (hct.tendsto z).comp hzs
  have := le_of_tendsto_of_tendsto hB hD hineq
  simp only [mul_zero, add_zero, sub_zero, neg_zero, zero_sub] at this
  exact this

/-- **The approximate supersolution inequality.** -/
theorem approx_super (H : Hyp T b d p G bbar dbar pbar Lp Lbd L' R₀ Dg CRb K m A Y θ N₀ CR)
    (hmom : ∀ a : ℝ, 0 ≤ a → Integrable fun h => G h * Real.exp (a * |h|))
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {z : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall z r ⊆ {z : ℝ × ℝ | z.1 ∈ Ioo 0 T}) {zs : ℕ → ℝ × ℝ}
    (hzs : Tendsto zs atTop (𝓝 z))
    (hev : ∀ᶠ j in atTop, zs j ∈ ball z r ∧ ∀ y ∈ closedBall z r,
      ApproxStep.surf (m j) (A j) (zs j) - ψ (zs j) ≤ ApproxStep.surf (m j) (A j) y - ψ y) :
    b (z.2 : Trait) - d (z.2 : Trait) +
      p (z.2 : Trait) * ∫ h, G h * Real.exp (h * fderiv ℝ ψ z (0, 1)) ≤ fderiv ℝ ψ z (1, 0) := by
  set q := fderiv ℝ ψ z (0, 1)
  have hI := integrable_exp_mul H.hG0 H.hGc hmom q
  have hI' : Integrable fun y => G y * Real.exp (q * y) :=
    hI.congr (Eventually.of_forall fun y => by simp only [mul_comm y q])
  have hR : ∀ R, 0 < R → b (z.2 : Trait) - d (z.2 : Trait) +
      p (z.2 : Trait) * ∫ y in (-R)..R, G y * Real.exp (q * y) ≤ fderiv ℝ ψ z (1, 0) := by
    intro R hR
    have hlim : Tendsto (fun ε₂ : ℝ => (b (z.2 : Trait) - d (z.2 : Trait)) +
        Real.exp (-(ε₂ * R)) * (p (z.2 : Trait) * ∫ y in (-R)..R, G y * Real.exp (q * y)))
        (𝓝[>] 0) (𝓝 ((b (z.2 : Trait) - d (z.2 : Trait)) + Real.exp (-(0 * R)) *
          (p (z.2 : Trait) * ∫ y in (-R)..R, G y * Real.exp (q * y)))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (continuous_const.add ((Real.continuous_exp.comp (continuous_id.mul
        continuous_const).neg).mul continuous_const)).tendsto 0
    have hle := le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε₂ hε₂ =>
      key_super H hψ hr hball hzs hev hR hε₂)
    rw [zero_mul, neg_zero, Real.exp_zero, one_mul] at hle
    exact hle
  have hlim : Tendsto (fun R : ℝ => b (z.2 : Trait) - d (z.2 : Trait) +
      p (z.2 : Trait) * ∫ y in (-R)..R, G y * Real.exp (q * y)) atTop
      (𝓝 (b (z.2 : Trait) - d (z.2 : Trait) + p (z.2 : Trait) *
        ∫ y, G y * Real.exp (q * y))) :=
    tendsto_const_nhds.add ((intervalIntegral_tendsto_integral hI' tendsto_neg_atTop_atBot
      tendsto_id).const_mul _)
  have := le_of_tendsto hlim ((eventually_gt_atTop 0).mono fun R hR' => hR R hR')
  have heq : ∫ y, G y * Real.exp (q * y) = ∫ h, G h * Real.exp (h * q) := by
    congr 1; funext y; rw [mul_comm q y]
  rw [heq] at this
  exact this

end Seq

end ApproxLimit

end WantedExt.Biology.HamiltonJacobiLimitWanted
