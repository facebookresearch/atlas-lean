/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal adhesion on a periodic interval

We use periodic lifts to the real line. The signed sensing integral is written as a difference
on the positive half of the sensing interval. The sign of the evolution operator is opposite to
that of the first component of the steady-state residual in (4.2b).
-/

@[expose] public section

noncomputable section

namespace NonlocalAdhesion

open MeasureTheory Set Real

/-- With unit sensing radius, response `h`, one-sided weight `ω` and profile `u`, the signed
adhesion signal is the integral of `(h(u(x+r)) − h(u(x−r))) ω(r)` over `0 ≤ r ≤ 1`.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Definition 3.2 and Remark 3.3. -/
def signal (h ω u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, (h (u (x + r)) - h (u (x - r))) * ω r

/-- The diffusion-minus-adhesion flux at strength `α`, for response `h`, one-sided weight `ω`
and density `u`, is `u′ − α u K[u]`, with unit diffusion and sensing radius.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (3.1), Lemma 3.1. -/
def flux (h ω : ℝ → ℝ) (α : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv u x - α * u x * signal h ω u x

/-- For period `L`, prescribed mean `b`, strength `α`, response `h`, weight `ω` and profile `u`,
the classical steady-state residual pairs the negative spatial derivative of the flux with the
mean error `(∫₀ᴸ u)/L − b`. Periodicity and regularity are imposed on solutions, not on this map.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (4.1)–(4.2b). -/
def steadyResidual (L b : ℝ) (h ω : ℝ → ℝ) (α : ℝ) (u : ℝ → ℝ) : (ℝ → ℝ) × ℝ :=
  (fun x => -deriv (flux h ω α u) x, (∫ x in (0 : ℝ)..L, u x) / L - b)

/-- For nonzero period `L`, any mean `b`, response `h`, weight `ω` and strength `α`, the
constant density `b` has zero steady-state residual.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (4.1) and Lemma 4.2. -/
theorem steadyResidual_const {L : ℝ} (hL : L ≠ 0) (b : ℝ) (h ω : ℝ → ℝ) (α : ℝ) :
    steadyResidual L b h ω α (fun _ => b) = 0 := by
  ext <;> simp [steadyResidual, flux, signal, hL, mul_div_cancel_left₀, smul_eq_mul]

/-- For any real reflection coordinate `a`, response `h`, weight `ω` and density `u`, applying
`K` to the reflected density `u(a−x)` gives the negative of the reflected signal.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemma 4.6. -/
theorem signal_reflect (h ω u : ℝ → ℝ) (a x : ℝ) :
    signal h ω (fun y => u (a - y)) x = -signal h ω u (a - x) := by
  unfold signal
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro r _
  rw [show a - (x + r) = a - x - r by ring, show a - (x - r) = a - x + r by ring]
  ring

private theorem flux_periodic (h ω : ℝ → ℝ) (α : ℝ) {u : ℝ → ℝ} {L : ℝ}
    (hu : Function.Periodic u L) : Function.Periodic (flux h ω α u) L := by
  have he : (fun y => u (y + L)) = u := funext hu
  intro x
  have hd := deriv_comp_add_const u L x
  rw [he] at hd
  have hk : signal h ω u (x + L) = signal h ω u x := by
    apply intervalIntegral.integral_congr
    intro r _
    rw [show x + L + r = (x + r) + L by ring, show x + L - r = (x - r) + L by ring,
      hu, hu]
  simp only [flux, hu x, hk, hd]

/-- Conservation of total mass between real times `s` and `t`. Each spatial slice of `u` is
continuous and `L`-periodic. The jointly continuous velocity `v` is both the classical time
derivative of `u` and the spatial derivative of its flux for response `h`, weight `ω` and strength
`α`. These hypotheses make both integrations in the classical conservation law legitimate.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemma 3.1. -/
theorem mass_conservation (h ω : ℝ → ℝ) (α L : ℝ) (u v : ℝ → ℝ → ℝ)
    (hu : ∀ t, Continuous (u t)) (hp : ∀ t, Function.Periodic (u t) L)
    (hv : Continuous v.uncurry)
    (ht : ∀ t x, HasDerivAt (fun τ => u τ x) (v t x) t)
    (hx : ∀ t x, HasDerivAt (flux h ω α (u t)) (v t x) x) (s t : ℝ) :
    (∫ x in (0 : ℝ)..L, u t x) = ∫ x in (0 : ℝ)..L, u s x := by
  have h₁ (x : ℝ) : (∫ τ in s..t, v τ x) = u t x - u s x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => ht τ x)
      ((hv.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have h₂ (τ : ℝ) : (∫ x in (0 : ℝ)..L, v τ x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hx τ x)
      ((hv.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    have hh := flux_periodic h ω α (hp τ) 0
    simpa using sub_eq_zero.mpr (by simpa using hh : flux h ω α (u τ) L = flux h ω α (u τ) 0)
  have hi : IntegrableOn v.uncurry (uIoc s t ×ˢ uIoc 0 L) :=
    (hv.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub ((hu t).intervalIntegrable _ _)
    ((hu s).intervalIntegrable _ _)]
  simp_rw [← h₁]
  rw [← intervalIntegral_intervalIntegral_swap hi]
  simp [h₂]

/-- The one-sided sine moment at angular wavenumber `q` is `∫₀¹ sin(qr) ω(r) dr`.
The periodic mode with index `n` has `q = 2πn/L`.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (3.4). -/
def sineMoment (ω : ℝ → ℝ) (q : ℝ) : ℝ := ∫ r in (0 : ℝ)..1, sin (q * r) * ω r

/-- At the homogeneous state `b`, the spatial evolution linearization acts on `v` by
`v″ − α b h′(b) (K₀[v])′`, where `K₀` uses the identity response and the weight `ω`.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (4.3), (4.11) and Remark 4.10. -/
def linearEvolution (h ω : ℝ → ℝ) (α b : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv v) x - α * b * deriv h b * deriv (signal id ω v) x

private theorem signal_cos (ω : ℝ → ℝ) (q : ℝ) :
    signal id ω (fun y => cos (q * y)) = fun x => (-2 * sineMoment ω q) * sin (q * x) := by
  funext x
  unfold signal sineMoment
  calc
    _ = ∫ r in (0 : ℝ)..1, (-2 * sin (q * x)) * (sin (q * r) * ω r) := by
      apply intervalIntegral.integral_congr
      intro r _
      simp only [id_eq, mul_add, mul_sub, cos_add, cos_sub]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

private theorem signal_sin (ω : ℝ → ℝ) (q : ℝ) :
    signal id ω (fun y => sin (q * y)) = fun x => (2 * sineMoment ω q) * cos (q * x) := by
  funext x
  unfold signal sineMoment
  calc
    _ = ∫ r in (0 : ℝ)..1, (2 * cos (q * x)) * (sin (q * r) * ω r) := by
      apply intervalIntegral.integral_congr
      intro r _
      simp only [id_eq, mul_add, mul_sub, sin_add, sin_sub]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

private theorem cos_deriv (q x : ℝ) :
    HasDerivAt (fun y => cos (q * y)) (-q * sin (q * x)) x := by
  convert ((hasDerivAt_id' x).const_mul q).cos using 1 <;> ring

private theorem sin_deriv (q x : ℝ) :
    HasDerivAt (fun y => sin (q * y)) (q * cos (q * x)) x := by
  convert ((hasDerivAt_id' x).const_mul q).sin using 1 <;> ring

/-- For any response `h`, one-sided weight `ω`, homogeneous density `b`, strength `α` and
wavenumber `q`, cosine and sine are multiplied by the evolution growth rate
`λ = q (2 α b h′(b) M(q) − q)`. This is the Fourier-mode equation, including the zero mode;
it asserts no simplicity or separation of different modes.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemma 3.11, (4.11) and Remark 4.10. -/
theorem mode_dispersion (h ω : ℝ → ℝ) (b α q x : ℝ) :
    let λq := q * (2 * α * b * deriv h b * sineMoment ω q - q)
    linearEvolution h ω α b (fun y => cos (q * y)) x = λq * cos (q * x) ∧
      linearEvolution h ω α b (fun y => sin (q * y)) x = λq * sin (q * x) := by
  have hc := funext fun y => (cos_deriv q y).deriv
  have hs := funext fun y => (sin_deriv q y).deriv
  constructor
  · simp only [linearEvolution, hc, signal_cos, ((sin_deriv q x).const_mul (-q)).deriv,
      ((sin_deriv q x).const_mul (-2 * sineMoment ω q)).deriv]
    ring
  · simp only [linearEvolution, hs, signal_sin, ((cos_deriv q x).const_mul q).deriv,
      ((cos_deriv q x).const_mul (2 * sineMoment ω q)).deriv]
    ring

/-- For periodic mode `n` at period `L` and mean `b`, the critical strength is
`nπ/(b h′(b) L Mₙ)`, with `Mₙ` the moment at `2πn/L`. Division is totalized; the neutral-mode
interpretation requires the nonvanishing conditions of `neutral_mode_iff`.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemma 4.7, (4.10). -/
def criticalStrength (h ω : ℝ → ℝ) (L b : ℝ) (n : ℕ) : ℝ :=
  (n * π) / (b * deriv h b * L * sineMoment ω (2 * π * n / L))

/-- For `L > 0`, `n > 0`, `b ≠ 0`, `h′(b) ≠ 0` and a nonzero sine moment at `q=2πn/L`, the
cosine mode is neutral identically in space exactly at `α = nπ/(b h′(b) L Mₙ)`.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemma 4.7 and Remark 4.10. -/
theorem neutral_mode_iff (h ω : ℝ → ℝ) {L b : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (hb : b ≠ 0) (hd : deriv h b ≠ 0) (hM : sineMoment ω (2 * π * n / L) ≠ 0) (α : ℝ) :
    (∀ x, linearEvolution h ω α b (fun y => cos ((2 * π * n / L) * y)) x = 0) ↔
      α = criticalStrength h ω L b n := by
  let q := 2 * π * n / L
  have hq : q ≠ 0 := by dsimp [q]; positivity
  have hfactor : (q * (2 * α * b * deriv h b * sineMoment ω q - q) = 0) ↔
      α = criticalStrength h ω L b n := by
    rw [mul_eq_zero, or_iff_right hq, sub_eq_zero, criticalStrength,
      eq_div_iff (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb hd) hL.ne') hM)]
    change 2 * α * b * deriv h b * sineMoment ω q = 2 * π * n / L ↔ _
    rw [eq_div_iff hL.ne']
    dsimp only [q]
    constructor <;> intro he <;> linarith only [he]
  constructor
  · intro hz
    have hh := hz 0
    rw [(mode_dispersion h ω b α q 0).1] at hh
    exact hfactor.mp (by simpa using hh)
  · intro he x
    rw [(mode_dispersion h ω b α q x).1, hfactor.mpr he, zero_mul]

end NonlocalAdhesion
