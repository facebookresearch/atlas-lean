/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.Analysis.ODE.BarrierDissipation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# Volterra-type Lyapunov integrals

For `φ : ℝ → ℝ` and `a : ℝ`, `lyapunovIntegral φ a x = ∫ₐˣ (1 - φ(a) / φ(σ)) dσ`. Let `φ` be
continuous, positive and strictly increasing on `(0, ∞)`, and `a > 0`. Then on `(0, ∞)` the
integral is differentiable in `x` with derivative `1 - φ(a) / φ(x)`, which has the sign of
`x - a`; so it decreases strictly on `(0, a]`, increases strictly on `[a, ∞)`, vanishes at `a`
and is nonnegative. For `φ = id` and `a, x > 0` it is the Volterra function
`x - a - a log (x / a)`. Korobeinikov and Maini build Lyapunov functions for epidemic models
with incidence `h(S) g(I)` from these integrals, with `φ = h` and `φ = g`.

## Main definitions

* `lyapunovIntegral`: the integral `∫ₐˣ (1 - φ(a) / φ(σ)) dσ`.

## Main results

* `hasDerivAt_lyapunovIntegral`: its derivative in `x`.
* `lyapunovIntegral_strictAntiOn`, `lyapunovIntegral_strictMonoOn`: it decreases strictly on
  `(0, a]` and increases strictly on `[a, ∞)`.
* `lyapunovIntegral_nonneg`: it is nonnegative on `(0, ∞)`.
* `abs_sub_lt_of_lyapunovIntegral_lt`: where it is small, `x` is close to `a`.
* `tendsto_of_dissipation`: if a nonnegative function `W` decreases at least at the rate
  `k (f - a) (1 - φ(a) / φ(f))` along a positive function `f` with bounded derivative, then
  `f → a` and `W` converges. This is the convergence step of the Lyapunov arguments of
  Korobeinikov and Maini, with `f` the susceptible fraction and `φ = h`.

## Implementation notes

The derivative is the fundamental theorem of calculus, `intervalIntegral.integral_hasDerivAt_right`,
and the monotonicity follows from the sign of the derivative. In `tendsto_of_dissipation`, the
dissipation `(f - a) (1 - φ(a) / φ(f))` is at least a positive constant while `|f - a| ≥ ε`
(`exists_le_mul_one_sub_div`), so
`MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation` gives `|f - a| → 0`;
`W` converges because it is nonincreasing and bounded below. Supporting public lemmas:
`lyapunovIntegral_self` (the integral vanishes at `x = a`), `lyapunovIntegral_id` (for `φ = id`
and `a, x > 0` it is `x - a - a log (x / a)`, from `integral_inv_of_pos`), `lyapunovIntegral_pos`
(it is positive at `x > 0` with `x ≠ a`), `mul_one_sub_div_nonneg` (`(x - a) (1 - φ(a) / φ(x))`
is nonnegative for `x > 0`) and `exists_le_mul_one_sub_div` (it is at least a positive constant
when moreover `|x - a| ≥ ε`).

## References

* A. Korobeinikov and P. K. Maini, "Non-linear incidence and stability of infectious disease
  models", Math. Med. Biol. 22 (2005) 113–128, the published version, read in the Oxford Research
  Archive's open copy: Eq. (4.4) and the paragraph after it, pp. 122–123, and Theorem 4.1 and its
  proof, pp. 123–126.
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.ODE.LyapunovIntegral

/-- **Volterra-type Lyapunov integral.** For `φ : ℝ → ℝ` and `a, x : ℝ`, the interval integral
`∫ₐˣ (1 - φ(a) / φ(σ)) dσ`, with a quotient by `φ(σ) = 0` read as `0` and the integral of a
non-integrable function read as `0`.

The source's version: the term `S - h(S*) ∫ₐˢ dτ / h(τ)` of the Lyapunov function (4.4), for `h`
positive and increasing, where `a`, with `0 < a ≪ 1`, is an arbitrary positive constant that is not
fixed and can be made sufficiently small, and the function is considered for `S ≥ a`; it differs
from `lyapunovIntegral h S* S` by a constant.

Source: A. Korobeinikov and P. K. Maini, "Non-linear incidence and stability of infectious disease
models", Math. Med. Biol. 22 (2005) 113–128 (the published version, read in the Oxford Research
Archive's open copy): Eq. (4.4) and the paragraph after it, p. 122. -/
noncomputable def lyapunovIntegral (φ : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∫ σ in a..x, (1 - φ a / φ σ)

variable {φ : ℝ → ℝ} {a : ℝ}

theorem lyapunovIntegral_self (φ : ℝ → ℝ) (a : ℝ) : lyapunovIntegral φ a a = 0 :=
  intervalIntegral.integral_same

/-- **Derivative of the Lyapunov integral.** Let `φ` be continuous and positive on `(0, ∞)`, and
`a > 0`. At every `x > 0`, `lyapunovIntegral φ a` has derivative `1 - φ(a) / φ(x)`.

The source's version: the Lyapunov function (4.4), defined for `S, E, I ≥ a`, has the partial
derivatives `∂V/∂S = 1 - h(S*)/h(S)` and `∂V/∂I = B (1 - g(I*)/g(I))`.

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): Section 4, Eq. (4.4) and the paragraph after it,
pp. 122–123; the statement for any `φ` continuous and positive on `(0, ∞)` and any base point
`a > 0` is derived here, from the fundamental theorem of calculus. -/
theorem hasDerivAt_lyapunovIntegral (hc : ContinuousOn φ (Ioi 0)) (hp : ∀ x, 0 < x → 0 < φ x)
    (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lyapunovIntegral φ a) (1 - φ a / φ x) x := by
  have hcont : ContinuousOn (fun σ => 1 - φ a / φ σ) (Ioi 0) :=
    continuousOn_const.sub (continuousOn_const.div hc fun σ hσ => (hp σ hσ).ne')
  have hsub : uIcc a x ⊆ Ioi 0 := fun σ hσ => by
    rcases mem_uIcc.1 hσ with h | h
    · exact ha.trans_le h.1
    · exact hx.trans_le h.1
  unfold lyapunovIntegral
  exact intervalIntegral.integral_hasDerivAt_right ((hcont.mono hsub).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hcont.continuousAt (Ioi_mem_nhds hx))

/-- **The Lyapunov integral increases to the right of its base point.** Let `φ` be continuous,
positive and strictly increasing on `(0, ∞)`, and `a > 0`. Then `lyapunovIntegral φ a` is strictly
increasing on `[a, ∞)`.

The source's version: since `h` and `g` grow monotonically, so do the partial derivatives
`∂V/∂S = 1 - h(S*)/h(S)` and `∂V/∂I = B (1 - g(I*)/g(I))` of the Lyapunov function (4.4), which
vanish at the endemic equilibrium `Q*`; hence `Q*` is the only extremum of (4.4).

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): Section 4, after Eq. (4.4), p. 123; the statement
for any `φ` continuous, positive and strictly increasing on `(0, ∞)` and any base point `a > 0` is
derived here, from the sign of the derivative. -/
theorem lyapunovIntegral_strictMonoOn (hc : ContinuousOn φ (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < φ x) (hm : StrictMonoOn φ (Ioi 0)) (ha : 0 < a) :
    StrictMonoOn (lyapunovIntegral φ a) (Ici a) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici a) (fun x hx => ?_) (fun x hx => ?_)
  · exact (hasDerivAt_lyapunovIntegral hc hp ha (ha.trans_le hx)).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hx
    have hx0 : 0 < x := ha.trans hx
    rw [(hasDerivAt_lyapunovIntegral hc hp ha hx0).deriv]
    have : φ a / φ x < 1 := (div_lt_one (hp x hx0)).2 (hm ha hx0 hx)
    linarith

/-- **The Lyapunov integral decreases to the left of its base point.** Let `φ` be continuous,
positive and strictly increasing on `(0, ∞)`, and `a > 0`. Then `lyapunovIntegral φ a` is strictly
decreasing on `(0, a]`.

The source's version: since `h` and `g` grow monotonically, so do the partial derivatives
`∂V/∂S = 1 - h(S*)/h(S)` and `∂V/∂I = B (1 - g(I*)/g(I))` of the Lyapunov function (4.4), which
vanish at the endemic equilibrium `Q*`; hence `Q*` is the only extremum of (4.4).

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): Section 4, after Eq. (4.4), p. 123; the statement
for any `φ` continuous, positive and strictly increasing on `(0, ∞)` and any base point `a > 0` is
derived here, from the sign of the derivative. -/
theorem lyapunovIntegral_strictAntiOn (hc : ContinuousOn φ (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < φ x) (hm : StrictMonoOn φ (Ioi 0)) (ha : 0 < a) :
    StrictAntiOn (lyapunovIntegral φ a) (Ioc 0 a) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 a) (fun x hx => ?_) (fun x hx => ?_)
  · exact (hasDerivAt_lyapunovIntegral hc hp ha hx.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc] at hx
    rw [(hasDerivAt_lyapunovIntegral hc hp ha hx.1).deriv]
    have : 1 < φ a / φ x := (one_lt_div (hp x hx.1)).2 (hm hx.1 ha hx.2)
    linarith

/-- **The Lyapunov integral is nonnegative.** Let `φ` be continuous, positive and strictly
increasing on `(0, ∞)`, and `a > 0`. Then `lyapunovIntegral φ a x ≥ 0` for every `x > 0`, with
`lyapunovIntegral φ a a = 0`.

The source's version: the endemic equilibrium `Q*` is the global minimum of the Lyapunov function
(4.4), which is therefore bounded from below.

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): Section 4, after Eq. (4.4), p. 123; the statement
for any `φ` continuous, positive and strictly increasing on `(0, ∞)` and any base point `a > 0` is
derived here, from `lyapunovIntegral_strictAntiOn` and `lyapunovIntegral_strictMonoOn`. -/
theorem lyapunovIntegral_nonneg (hc : ContinuousOn φ (Ioi 0)) (hp : ∀ x, 0 < x → 0 < φ x)
    (hm : StrictMonoOn φ (Ioi 0)) (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    0 ≤ lyapunovIntegral φ a x := by
  rcases le_total x a with hxa | hxa
  · have := (lyapunovIntegral_strictAntiOn hc hp hm ha).antitoneOn ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa
    rwa [lyapunovIntegral_self] at this
  · have := (lyapunovIntegral_strictMonoOn hc hp hm ha).monotoneOn (mem_Ici.2 le_rfl)
      (mem_Ici.2 hxa) hxa
    rwa [lyapunovIntegral_self] at this

-- For `φ` continuous, positive and strictly increasing on `(0, ∞)` and `a > 0`, the integral is
-- positive at every `x > 0` other than `a`.
theorem lyapunovIntegral_pos (hc : ContinuousOn φ (Ioi 0)) (hp : ∀ x, 0 < x → 0 < φ x)
    (hm : StrictMonoOn φ (Ioi 0)) (ha : 0 < a) {x : ℝ} (hx : 0 < x) (hxa : x ≠ a) :
    0 < lyapunovIntegral φ a x := by
  rcases lt_or_gt_of_ne hxa with h | h
  · have := lyapunovIntegral_strictAntiOn hc hp hm ha ⟨hx, h.le⟩ ⟨ha, le_rfl⟩ h
    rwa [lyapunovIntegral_self] at this
  · have := lyapunovIntegral_strictMonoOn hc hp hm ha (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h
    rwa [lyapunovIntegral_self] at this

/-- **Small values of the Lyapunov integral force closeness to the base point.** Let `φ` be
continuous, positive and strictly increasing on `(0, ∞)`, and `0 < ε < a`. If `x > 0` and
`lyapunovIntegral φ a x` is smaller than both `lyapunovIntegral φ a (a - ε)` and
`lyapunovIntegral φ a (a + ε)`, then `|x - a| < ε`.

The source's version: the endemic equilibrium `Q*` is the only extremum and the global minimum of
the Lyapunov function (4.4).

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): Section 4, after Eq. (4.4), p. 123; the statement
for any `φ` continuous, positive and strictly increasing on `(0, ∞)` and any base point `a > 0` is
derived here, from `lyapunovIntegral_strictAntiOn` and `lyapunovIntegral_strictMonoOn`. -/
theorem abs_sub_lt_of_lyapunovIntegral_lt (hc : ContinuousOn φ (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < φ x) (hm : StrictMonoOn φ (Ioi 0)) (ha : 0 < a) {ε x : ℝ}
    (hε : 0 < ε) (hεa : ε < a) (hx : 0 < x)
    (h₁ : lyapunovIntegral φ a x < lyapunovIntegral φ a (a - ε))
    (h₂ : lyapunovIntegral φ a x < lyapunovIntegral φ a (a + ε)) : |x - a| < ε := by
  rw [abs_lt]
  constructor
  · by_contra hcon
    push Not at hcon
    have := (lyapunovIntegral_strictAntiOn hc hp hm ha).antitoneOn ⟨hx, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith : x ≤ a - ε)
    linarith
  · by_contra hcon
    push Not at hcon
    have := (lyapunovIntegral_strictMonoOn hc hp hm ha).monotoneOn (mem_Ici.2 (by linarith))
      (mem_Ici.2 (by linarith)) (by linarith : a + ε ≤ x)
    linarith

-- For `φ` positive and strictly increasing on `(0, ∞)` and `a > 0`,
-- `(x - a) (1 - φ(a) / φ(x)) ≥ 0` for `x > 0`.
theorem mul_one_sub_div_nonneg (hp : ∀ x, 0 < x → 0 < φ x) (hm : StrictMonoOn φ (Ioi 0))
    (ha : 0 < a) {x : ℝ} (hx : 0 < x) : 0 ≤ (x - a) * (1 - φ a / φ x) := by
  have hφx := hp x hx
  rcases le_total x a with h | h
  · have : 1 ≤ φ a / φ x := (one_le_div hφx).2 (hm.monotoneOn hx ha h)
    nlinarith
  · have : φ a / φ x ≤ 1 := (div_le_one hφx).2 (hm.monotoneOn ha hx h)
    nlinarith

-- For `φ` positive and strictly increasing on `(0, ∞)`, `a > 0` and `ε > 0`, some `c > 0` has
-- `c ≤ (x - a) (1 - φ(a) / φ(x))` wherever `x > 0` and `|x - a| ≥ ε`.
theorem exists_le_mul_one_sub_div (hp : ∀ x, 0 < x → 0 < φ x) (hm : StrictMonoOn φ (Ioi 0))
    (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ x, 0 < x → ε ≤ |x - a| → c ≤ (x - a) * (1 - φ a / φ x) := by
  set ε' := min ε (a / 2) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by linarith)
  have hε'le : ε' ≤ a / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hpa := hp a ha
  have hp₁ := hp (a + ε') (by linarith)
  have hp₂ := hp (a - ε') (by linarith)
  have hup : φ a < φ (a + ε') := hm ha (show (0 : ℝ) < a + ε' by linarith) (by linarith)
  have hdown : φ (a - ε') < φ a := hm (show (0 : ℝ) < a - ε' by linarith) ha (by linarith)
  set c₁ := 1 - φ a / φ (a + ε') with hc₁
  set c₂ := φ a / φ (a - ε') - 1 with hc₂
  have hc₁pos : 0 < c₁ := by
    have : φ a / φ (a + ε') < 1 := (div_lt_one hp₁).2 hup
    linarith
  have hc₂pos : 0 < c₂ := by
    have : 1 < φ a / φ (a - ε') := (one_lt_div hp₂).2 hdown
    linarith
  refine ⟨ε' * min c₁ c₂, by positivity, fun x hx hxε => ?_⟩
  have hφx := hp x hx
  rcases le_or_gt 0 (x - a) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hxε
    have hφ : φ (a + ε') ≤ φ x :=
      hm.monotoneOn (show (0 : ℝ) < a + ε' by linarith) hx (by linarith)
    have hq : φ a / φ x ≤ φ a / φ (a + ε') := div_le_div_of_nonneg_left hpa.le hp₁ hφ
    have hfac : c₁ ≤ 1 - φ a / φ x := by rw [hc₁]; linarith
    calc ε' * min c₁ c₂ ≤ ε' * c₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) hε'pos.le
      _ ≤ (x - a) * (1 - φ a / φ x) := mul_le_mul (by linarith) hfac hc₁pos.le hpos
  · rw [abs_of_neg hneg] at hxε
    have hφ : φ x ≤ φ (a - ε') :=
      hm.monotoneOn hx (show (0 : ℝ) < a - ε' by linarith) (by linarith)
    have hq : φ a / φ (a - ε') ≤ φ a / φ x := div_le_div_of_nonneg_left hpa.le hφx hφ
    have hfac : c₂ ≤ φ a / φ x - 1 := by rw [hc₂]; linarith
    calc ε' * min c₁ c₂ ≤ ε' * c₂ := mul_le_mul_of_nonneg_left (min_le_right _ _) hε'pos.le
      _ ≤ (a - x) * (φ a / φ x - 1) := mul_le_mul (by linarith) hfac hc₂pos.le (by linarith)
      _ = (x - a) * (1 - φ a / φ x) := by ring

open Filter Topology in
/-- **Convergence from a Volterra-type dissipation.** Let `φ` be positive and strictly increasing
on `(0, ∞)`, `a > 0` and `k > 0`. Let `f, W : ℝ → ℝ` have derivatives `f'` and `W'`
within `[0, ∞)` at every `t ≥ 0`, with `f > 0`, `|f'| ≤ M`, `W ≥ 0` and
`W' ≤ -k (f - a) (1 - φ(a) / φ(f))` on `[0, ∞)`. Then `f(t) → a` and `W(t) → L` as `t → ∞`, for
some `L ≥ 0`.

The source's version: the asymptotic stability theorem, which the source attributes to Barbashin
(1970) and to La Salle and Lefschetz (1961), applied to the Lyapunov function (4.4), whose
derivative along the solutions is nonpositive, gives global asymptotic stability.

Source: A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version,
read in the Oxford Research Archive's open copy): proof of Theorem 4.1, pp. 123–126, with the
asymptotic stability theorem and its attribution on p. 124; this convergence step, for any `φ`
positive and strictly increasing on `(0, ∞)`, is derived here, from
`MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation`. -/
theorem tendsto_of_dissipation (hp : ∀ x, 0 < x → 0 < φ x) (hm : StrictMonoOn φ (Ioi 0))
    (ha : 0 < a) {k M : ℝ} (hk : 0 < k) {f f' W W' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (hfpos : ∀ t, 0 ≤ t → 0 < f t)
    (hfM : ∀ t, 0 ≤ t → |f' t| ≤ M)
    (hW : ∀ t, 0 ≤ t → HasDerivWithinAt W (W' t) (Ici 0) t) (hW0 : ∀ t, 0 ≤ t → 0 ≤ W t)
    (hW' : ∀ t, 0 ≤ t → W' t ≤ -(k * ((f t - a) * (1 - φ a / φ (f t))))) :
    Tendsto f atTop (𝓝 a) ∧ ∃ L, 0 ≤ L ∧ Tendsto W atTop (𝓝 L) := by
  open MathlibExt.Analysis.ODE.BarrierDissipation in
  have hanti : AntitoneOn W (Ici 0) := by
    intro s hs t _ hst
    have := le_sub_of_deriv_le (c := 0) hs hst hW fun τ hτ => by
      have h1 := hW' τ (le_trans hs hτ.1)
      have h2 := mul_nonneg hk.le (mul_one_sub_div_nonneg hp hm ha (hfpos τ (le_trans hs hτ.1)))
      linarith
    linarith
  refine ⟨?_, ?_⟩
  · have hg := tendsto_zero_of_dissipation (W := W) (g := fun t => |f t - a|) (t₀ := 0)
      (M := M) (m := 0) hanti hW0 (fun _ _ => abs_nonneg _) (fun s t hs hst => ?_)
      (fun ε hε => ?_)
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Real.norm_eq_abs] using hg
    · have h1 := abs_sub_abs_le_abs_sub (f t - a) (f s - a)
      have h2 := norm_sub_le_of_deriv (f := f) (f' := f') hf
        (fun τ hτ => by rw [Real.norm_eq_abs]; exact hfM τ hτ) hs hst
      rw [Real.norm_eq_abs] at h2
      have h3 : f t - a - (f s - a) = f t - f s := by ring
      rw [h3] at h1
      linarith
    · obtain ⟨c, hc0, hcle⟩ := exists_le_mul_one_sub_div hp hm ha hε
      refine ⟨k * c, by positivity, fun s t hs hst hgε => ?_⟩
      refine le_sub_of_deriv_le hs hst hW fun τ hτ => ?_
      have h1 := hW' τ (le_trans hs hτ.1)
      have h2 := hcle (f τ) (hfpos τ (le_trans hs hτ.1)) (hgε τ hτ)
      have h3 := mul_le_mul_of_nonneg_left h2 hk.le
      linarith
  · set W₁ : ℝ → ℝ := fun t => W (max t 0) with hW₁
    have hanti₁ : Antitone W₁ := fun s t hst =>
      hanti (le_max_right s 0) (le_max_right t 0) (max_le_max hst le_rfl)
    have hbdd : BddBelow (Set.range W₁) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact hW0 _ (le_max_right t 0)⟩
    refine ⟨⨅ t, W₁ t, le_ciInf fun t => hW0 _ (le_max_right t 0),
      (tendsto_atTop_ciInf hanti₁ hbdd).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [hW₁, max_eq_left ht]

theorem lyapunovIntegral_id {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    lyapunovIntegral id a x = x - a - a * Real.log (x / a) := by
  have hne : ∀ σ ∈ uIcc a x, σ ≠ 0 := fun σ hσ => by
    rcases mem_uIcc.1 hσ with h | h
    · exact (ha.trans_le h.1).ne'
    · exact (hx.trans_le h.1).ne'
  have hi : IntervalIntegrable (fun σ : ℝ => σ⁻¹) MeasureTheory.volume a x :=
    intervalIntegral.intervalIntegrable_inv hne continuousOn_id
  unfold lyapunovIntegral
  simp only [id, div_eq_mul_inv]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul a),
    intervalIntegral.integral_const_mul, integral_inv_of_pos ha hx, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, div_eq_mul_inv]

end MathlibExt.Analysis.ODE.LyapunovIntegral
