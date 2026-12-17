/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ScalarCalculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Slopes on log–log axes and kernel smoothing in log space

The slope of a function `f : ℝ → ℝ` on log–log axes at `s` is the derivative of `log f` with
respect to `log s`,

$$\frac{d \log f}{d \log s} = \frac{d}{du} \log f(e^u) \Big|_{u = \log s}.$$

A power law `c * s ^ α` with `0 < c` has slope `α`, and a positive function that is
differentiable on `(0, ∞)` has slope `α` at every `0 < s` exactly when it is the power law
`f 1 * s ^ α` there. Values `y i` observed at positions `x i`, for `i` in a finite set `T`, are
smoothed in log space by the kernel average with weights $w_i(s) = K(\log s - \log x_i)$,

$$\hat y(s) = \frac{\sum_{i \in T} w_i(s)\, y_i}{\sum_{i \in T} w_i(s)},$$

and with a positive kernel, a nonempty `T` and positive values the log–log slope of the smoothed
curve does not change when every value is multiplied by the same nonzero constant.

## Conventions

* `Real.log x = Real.log |x|` and `Real.log 0 = 0`, so only positive arguments of `log` are
  meaningful; `deriv` is `0` where the function is not differentiable.
* The smoothed curve is a quotient by the total kernel weight, which is `0` when that weight is
  `0`.

## Main definitions

* `MetaMathlibExt.logLogSlope f s`: the slope `d log f / d log s` at `s`.
* `MetaMathlibExt.logKernelSmooth K T x y s`: the kernel average in log position at `s`.

## Main results

* `MetaMathlibExt.logLogSlope_eq_of_hasDerivAt`: for `0 < s`, `f s ≠ 0` and a derivative `f'` of
  `f` at `s`, the slope is `s * f' / f s`.
* `MetaMathlibExt.logLogSlope_eq_mul_logDeriv`: for `0 < s`, `f` differentiable at `s` and
  `f s ≠ 0`, the slope is `s * logDeriv f s` (Mathlib's logarithmic derivative).
* `MetaMathlibExt.logLogSlope_const_mul_rpow`: for `0 < c` the power law `c * t ^ α` has slope
  `α` at every `s`.
* `MetaMathlibExt.logLogSlope_const_mul`: for `c ≠ 0` and `f` nonvanishing on `(0, ∞)`,
  multiplying `f` by `c` leaves the slope unchanged.
* `MetaMathlibExt.logLogSlope_eq_iff_eq_mul_rpow`: for `f` positive and differentiable on
  `(0, ∞)`, the slope is `α` at every `0 < s` if and only if `f s = f 1 * s ^ α` for every
  `0 < s`.
* `MetaMathlibExt.logKernelSmooth_eq_centerMass`: the smoothed value is Mathlib's
  `Finset.centerMass` of the values with the kernel weights.
* `MetaMathlibExt.logKernelSmooth_const`: with nonzero total weight at `s`, smoothing constant
  values gives the constant.
* `MetaMathlibExt.logKernelSmooth_const_mul`: multiplying the values by `c` multiplies the
  smoothed value by `c`.
* `MetaMathlibExt.logKernelSmooth_pos`: for a positive kernel, a nonempty `T` and positive values
  the smoothed value is positive.
* `MetaMathlibExt.differentiableAt_logKernelSmooth`: for a differentiable kernel, `s ≠ 0` and
  nonzero total weight at `s`, the smoothed curve is differentiable at `s`.
* `MetaMathlibExt.logLogSlope_logKernelSmooth_const_mul`: for a positive kernel, a nonempty `T`,
  positive values and `c ≠ 0`, the smoothed values `c * y i` and `y i` have the same slope.

## References

* Open2C, N. Abdennur, S. Abraham, G. Fudenberg, I. M. Flyamer, A. A. Galitsyna,
  A. Goloborodko, M. Imakaev, B. A. Oksuz, S. V. Venev and Y. Xiao, "Cooltools: enabling
  high-resolution Hi-C analysis in Python", PLoS Computational Biology 20 (2024) e1012067,
  Results, "Contacts-vs-distance & expected", paragraphs 1 and 2,
  <https://doi.org/10.1371/journal.pcbi.1012067>.
* `ScalarCalculus.hasDerivAt_logb_powerLaw` (`MathlibExt/Analysis/ScalarCalculus`): constant
  slope of a power law in base-`b` log–log coordinates.
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Slope on log–log axes.** For `f : ℝ → ℝ` and `s : ℝ`,
`logLogSlope f s = deriv (fun u => Real.log (f (Real.exp u))) (Real.log s)`, the derivative of
`log f` with respect to `log s`, written `d log f / d log s`. Lean conventions: the point is
`Real.log s`, which is `Real.log |s|` (and `0` at `s = 0`); `Real.log 0 = 0`; and `deriv` is `0`
where the function is not differentiable.

Source: Open2C (N. Abdennur et al.), "Cooltools: enabling high-resolution Hi-C analysis in
Python", PLoS Comput. Biol. 20 (2024) e1012067, Results, "Contacts-vs-distance & expected",
paragraphs 1–2 (the shape of `P(s)`, quantified with its derivative). -/
noncomputable def logLogSlope (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv (fun u => Real.log (f (Real.exp u))) (Real.log s)

/-- **Chain rule for the log–log slope.** If `0 < s`, `f s ≠ 0` and `f` has derivative `f'` at
`s`, then `u ↦ log (f (exp u))` has derivative `s * f' / f s` at `log s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (the derivative of `P(s)`). -/
theorem hasDerivAt_log_comp_exp {f : ℝ → ℝ} {f' s : ℝ} (hs : 0 < s) (hf : HasDerivAt f f' s)
    (hfs : f s ≠ 0) :
    HasDerivAt (fun u => Real.log (f (Real.exp u))) (s * f' / f s) (Real.log s) := by
  have he : Real.exp (Real.log s) = s := Real.exp_log hs
  have hf' : HasDerivAt f f' (Real.exp (Real.log s)) := by rw [he]; exact hf
  have h1 : HasDerivAt (fun u => f (Real.exp u)) (f' * Real.exp (Real.log s)) (Real.log s) :=
    hf'.comp (Real.log s) (Real.hasDerivAt_exp (Real.log s))
  have h2 := h1.log (by rw [he]; exact hfs)
  convert h2 using 1
  rw [he]
  ring

/-- **Log–log slope from a derivative.** If `0 < s`, `f s ≠ 0` and `f` has derivative `f'` at
`s`, then `logLogSlope f s = s * f' / f s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (the derivative of `P(s)`). -/
theorem logLogSlope_eq_of_hasDerivAt {f : ℝ → ℝ} {f' s : ℝ} (hs : 0 < s)
    (hf : HasDerivAt f f' s) (hfs : f s ≠ 0) : logLogSlope f s = s * f' / f s :=
  (hasDerivAt_log_comp_exp hs hf hfs).deriv

/-- **Log–log slope and the logarithmic derivative.** If `0 < s`, `f` is differentiable at `s` and
`f s ≠ 0`, then `logLogSlope f s = s * logDeriv f s`, with Mathlib's `logDeriv f s = f' s / f s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (the derivative of `P(s)`). -/
theorem logLogSlope_eq_mul_logDeriv {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hf : DifferentiableAt ℝ f s) (hfs : f s ≠ 0) : logLogSlope f s = s * logDeriv f s := by
  rw [logLogSlope_eq_of_hasDerivAt hs hf.hasDerivAt hfs, logDeriv_apply, mul_div_assoc]

/-- **The log–log slope sees only positive arguments.** If `f t = g t` for every `0 < t`, then
`logLogSlope f s = logLogSlope g s` for every `s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (`P(s)` at separations `s`). -/
theorem logLogSlope_congr {f g : ℝ → ℝ} (h : ∀ t, 0 < t → f t = g t) (s : ℝ) :
    logLogSlope f s = logLogSlope g s := by
  unfold logLogSlope
  congr 1
  funext u
  rw [h _ (Real.exp_pos u)]

/-- **Power laws have constant log–log slope.** For `0 < c` and every real `α` and `s`, the
power law `t ↦ c * t ^ α` has `logLogSlope (fun t => c * t ^ α) s = α`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (the scaling of `P(s)`). -/
theorem logLogSlope_const_mul_rpow {c : ℝ} (hc : 0 < c) (α s : ℝ) :
    logLogSlope (fun t => c * t ^ α) s = α := by
  have he1 : Real.exp 1 ≠ 1 := by
    rw [Ne, Real.exp_eq_one_iff]
    exact one_ne_zero
  have h := ScalarCalculus.hasDerivAt_logb_powerLaw (c := c) (x₀ := 1) (r := α)
    (Real.exp_pos 1) he1 hc one_pos (Real.log s)
  have heq : (fun u => Real.logb (Real.exp 1) (c * (Real.exp 1 ^ u / 1) ^ α)) =
      fun u => Real.log (c * Real.exp u ^ α) := by
    funext u
    rw [← Real.log_div_log, Real.log_exp]
    simp only [div_one, Real.exp_one_rpow]
  rw [heq] at h
  exact h.deriv

/-- **Constant factors do not change the log–log slope.** If `c ≠ 0` and `f t ≠ 0` for every
`0 < t`, then `logLogSlope (fun t => c * f t) s = logLogSlope f s` for every `s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraphs 1–2 (`P(s)` from raw or balanced data). -/
theorem logLogSlope_const_mul {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (hf : ∀ t, 0 < t → f t ≠ 0)
    (s : ℝ) : logLogSlope (fun t => c * f t) s = logLogSlope f s := by
  unfold logLogSlope
  have h : (fun u => Real.log (c * f (Real.exp u))) =
      fun u => Real.log c + Real.log (f (Real.exp u)) := by
    funext u
    exact Real.log_mul hc (hf _ (Real.exp_pos u))
  rw [h, deriv_const_add]

/-- **Constant log–log slope forces a power law.** Let `f t > 0` for every `0 < t`, let `f` be
differentiable on `(0, ∞)`, and let `logLogSlope f t = α` for every `0 < t`. Then
`f t = f 1 * t ^ α` for every `0 < t`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (the scaling of `P(s)` and its derivative). -/
theorem eq_mul_rpow_of_logLogSlope_eq {f : ℝ → ℝ} {α : ℝ} (hpos : ∀ t, 0 < t → 0 < f t)
    (hd : DifferentiableOn ℝ f (Set.Ioi 0)) (hslope : ∀ t, 0 < t → logLogSlope f t = α) :
    ∀ t, 0 < t → f t = f 1 * t ^ α := by
  have hderiv : ∀ u, HasDerivAt (fun u => Real.log (f (Real.exp u)) - α * u) 0 u := by
    intro u
    have he : 0 < Real.exp u := Real.exp_pos u
    have hfd : HasDerivAt f (deriv f (Real.exp u)) (Real.exp u) :=
      ((hd _ he).differentiableAt (Ioi_mem_nhds he)).hasDerivAt
    have h1 := hasDerivAt_log_comp_exp he hfd (hpos _ he).ne'
    rw [Real.log_exp] at h1
    have h2 : Real.exp u * deriv f (Real.exp u) / f (Real.exp u) = α := by
      rw [← hslope _ he, logLogSlope_eq_of_hasDerivAt he hfd (hpos _ he).ne']
    have h3 := h1.sub ((hasDerivAt_id' u).const_mul α)
    convert h3 using 1
    rw [h2]
    ring
  have hconst : ∀ u, Real.log (f (Real.exp u)) - α * u = Real.log (f (Real.exp 0)) - α * 0 :=
    fun u => is_const_of_deriv_eq_zero (fun v => (hderiv v).differentiableAt)
      (fun v => (hderiv v).deriv) u 0
  intro t ht
  have key := hconst (Real.log t)
  simp only [Real.exp_log ht, Real.exp_zero, mul_zero, sub_zero] at key
  have hft := hpos t ht
  have hf1 := hpos 1 one_pos
  rw [← Real.exp_log hft, ← Real.exp_log hf1, Real.rpow_def_of_pos ht, ← Real.exp_add]
  congr 1
  linear_combination key

/-- **Power laws are the functions of constant log–log slope.** Let `f t > 0` for every `0 < t`
and let `f` be differentiable on `(0, ∞)`. Then `logLogSlope f t = α` for every `0 < t` if and
only if `f t = f 1 * t ^ α` for every `0 < t`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (the scaling of `P(s)` and its derivative). -/
theorem logLogSlope_eq_iff_eq_mul_rpow {f : ℝ → ℝ} {α : ℝ} (hpos : ∀ t, 0 < t → 0 < f t)
    (hd : DifferentiableOn ℝ f (Set.Ioi 0)) :
    (∀ t, 0 < t → logLogSlope f t = α) ↔ ∀ t, 0 < t → f t = f 1 * t ^ α := by
  refine ⟨eq_mul_rpow_of_logLogSlope_eq hpos hd, fun h t _ => ?_⟩
  rw [logLogSlope_congr (g := fun t => f 1 * t ^ α) h, logLogSlope_const_mul_rpow (hpos 1 one_pos)]

/-- **Kernel smoothing in log space.** For a kernel `K : ℝ → ℝ`, a finite set `T` of indices,
positions `x : ι → ℝ` and values `y : ι → ℝ`, the smoothed value at `s` is the kernel-weighted
average of the values, with weights `K (log s - log (x i))`:
`logKernelSmooth K T x y s = (∑ i ∈ T, K (log s - log (x i)) * y i) / W`, where
`W = ∑ i ∈ T, K (log s - log (x i))`; this is Mathlib's center of mass `Finset.centerMass` of
the values with these weights (`logKernelSmooth_eq_centerMass`). Lean conventions: `log` is
`Real.log`, and the quotient is `0` when `W = 0`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (`P(s)` curves smoothed in log space). -/
noncomputable def logKernelSmooth {ι : Type*} (K : ℝ → ℝ) (T : Finset ι) (x y : ι → ℝ)
    (s : ℝ) : ℝ :=
  (∑ i ∈ T, K (Real.log s - Real.log (x i)) * y i) / ∑ i ∈ T, K (Real.log s - Real.log (x i))

section Smooth

variable {ι : Type*} (K : ℝ → ℝ) (T : Finset ι) (x y : ι → ℝ)

/-- **Log-space smoothing is a center of mass.** `logKernelSmooth K T x y s` is Mathlib's
`Finset.centerMass` of the values `y i`, `i ∈ T`, with the weights `K (log s - log (x i))`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (`P(s)` curves smoothed in log space). -/
theorem logKernelSmooth_eq_centerMass (s : ℝ) :
    logKernelSmooth K T x y s = T.centerMass (fun i => K (Real.log s - Real.log (x i))) y := by
  simp only [logKernelSmooth, Finset.centerMass, smul_eq_mul, div_eq_inv_mul]

/-- **Log-space smoothing reproduces constants.** If the total weight
`∑ i ∈ T, K (log s - log (x i))` is not `0`, smoothing the constant values `c` gives `c` at `s`
(Mathlib's `Finset.centerMass_const`).

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (`P(s)` curves smoothed in log space). -/
theorem logKernelSmooth_const (c : ℝ) {s : ℝ}
    (hW : ∑ i ∈ T, K (Real.log s - Real.log (x i)) ≠ 0) :
    logKernelSmooth K T x (fun _ => c) s = c := by
  rw [logKernelSmooth_eq_centerMass]
  exact Finset.centerMass_const hW c

/-- **Log-space smoothing commutes with scaling.** Multiplying every value by `c` multiplies the
smoothed value by `c` (Mathlib's `Finset.centerMass_smul`):
`logKernelSmooth K T x (fun i => c * y i) s = c * logKernelSmooth K T x y s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (`P(s)` curves smoothed in log space). -/
theorem logKernelSmooth_const_mul (c s : ℝ) :
    logKernelSmooth K T x (fun i => c * y i) s = c * logKernelSmooth K T x y s := by
  simpa only [logKernelSmooth_eq_centerMass, smul_eq_mul] using
    Finset.centerMass_smul (w := fun i => K (Real.log s - Real.log (x i))) c T y

variable {K T x y}

/-- **Log-space smoothing of positive values is positive.** If `K u > 0` for every `u`, `T` is
nonempty and `y i > 0` for every `i ∈ T`, then `0 < logKernelSmooth K T x y s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (`P(s)` curves smoothed in log space). -/
theorem logKernelSmooth_pos (hK : ∀ u, 0 < K u) (hT : T.Nonempty) (hy : ∀ i ∈ T, 0 < y i)
    (s : ℝ) : 0 < logKernelSmooth K T x y s :=
  div_pos (Finset.sum_pos (fun i hi => mul_pos (hK _) (hy i hi)) hT)
    (Finset.sum_pos (fun _ _ => hK _) hT)

/-- **The log-space smoothed curve is differentiable.** If `K` is differentiable, `s ≠ 0` and
the total weight `∑ i ∈ T, K (log s - log (x i))` is not `0`, then
`logKernelSmooth K T x y` is differentiable at `s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (smoothing makes the derivative of `P(s)` more
robust to compute). -/
theorem differentiableAt_logKernelSmooth (hK : Differentiable ℝ K) {s : ℝ} (hs : s ≠ 0)
    (hW : ∑ i ∈ T, K (Real.log s - Real.log (x i)) ≠ 0) :
    DifferentiableAt ℝ (logKernelSmooth K T x y) s := by
  have hlog : DifferentiableAt ℝ Real.log s := Real.differentiableAt_log hs
  have hterm : ∀ i, DifferentiableAt ℝ (fun t => K (Real.log t - Real.log (x i))) s :=
    fun i => (hK _).comp s (hlog.sub_const _)
  rw [show logKernelSmooth K T x y = fun t =>
      (∑ i ∈ T, K (Real.log t - Real.log (x i)) * y i) /
        ∑ i ∈ T, K (Real.log t - Real.log (x i)) from rfl]
  refine DifferentiableAt.div ?_ ?_ hW
  · exact DifferentiableAt.fun_sum fun i _ => (hterm i).mul_const _
  · exact DifferentiableAt.fun_sum fun i _ => hterm i

/-- **Scaling the values does not change the slope of the smoothed curve.** If `K u > 0` for
every `u`, `T` is nonempty, `y i > 0` for every `i ∈ T` and `c ≠ 0`, then the smoothed curves of
the values `c * y i` and `y i` have the same log–log slope at every `s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (smoothed `P(s)`, raw or balanced data, and its
derivative). -/
theorem logLogSlope_logKernelSmooth_const_mul (hK : ∀ u, 0 < K u) (hT : T.Nonempty)
    (hy : ∀ i ∈ T, 0 < y i) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    logLogSlope (logKernelSmooth K T x fun i => c * y i) s =
      logLogSlope (logKernelSmooth K T x y) s := by
  have h : logKernelSmooth K T x (fun i => c * y i) = fun t => c * logKernelSmooth K T x y t :=
    funext fun t => logKernelSmooth_const_mul K T x y c t
  rw [h, logLogSlope_const_mul hc fun t _ => (logKernelSmooth_pos hK hT hy t).ne']

end Smooth

end MetaMathlibExt
