/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.DelayInstability

/-!
# Scalar linear delay equations: characteristic roots and comparison bounds

Facts about the scalar linear delay equation `x'(t) = -c x(t) + a x(t - u)` with a delay
`u ≥ 0`, and comparison bounds for scalar differential inequalities, used in threshold analyses of
epidemic models with a delay.

* **Characteristic roots.** The characteristic equation of `x'(t) = -c x(t) + a x(t - u)` is
  `ζ + c - a e^{-ζ u} = 0`, `ζ ∈ ℂ`. If `|a| < c`, every root has negative real part, whatever
  the delay; if `c ≤ a`, there is a real root `ζ ≥ 0`. So, for `a ≥ 0`, all roots lie in the open
  left half-plane exactly when `a < c`.
* **Comparison bounds.** If `f` is continuous on `[t₀, ∞)` with right derivative `f'` satisfying
  `f' ≤ K - k f` there, with `k > 0`, then
  `f(t) ≤ K / k + max (f(t₀) - K / k) 0 · e^{-k (t - t₀)}` for `t ≥ t₀`. If instead
  `f' ≤ g - k f` with a forcing `g` that is eventually at most `G + ε` for every `ε > 0`, then `f`
  is eventually at most `G / k + ε` for every `ε > 0`; symmetrically for lower bounds.
* **A delayed logistic inequality.** If `0 ≤ x ≤ M` and
  `x'(t) ≤ β (M - x(t)) x(t - u) - c x(t)` with `β, c > 0`, then
  `limsup x ≤ max (M - c / β) 0`.

## Main results

* `re_neg_of_eq_zero`: if `u ≥ 0` and `|a| < c`, every root of `ζ + c - a e^{-ζ u} = 0` has
  negative real part.
* `exists_nonneg_root_of_le`: if `u ≥ 0` and `c ≤ a`, the equation has a real root `r ≥ 0`.
* `forall_re_neg_iff`: for `u ≥ 0` and `a ≥ 0`, every root has negative real part iff `a < c`.
* `le_of_hasDerivWithinAt_le`, `eventually_le_of_hasDerivWithinAt_le`,
  `eventually_ge_of_hasDerivWithinAt_ge`: the comparison bounds.
* `eventually_le_of_delayed_logistic`: the bound under the delayed logistic inequality.

## References

* D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
  education campaigns", arXiv:2101.05925v2 (2021), Section 3, Lemma 3.1 and its proof (the three
  cases for `ζ + (μ + d) - β₀ (B / μ) e^{-ζ u} = 0`), Lemma 3.2 and its proof (the delayed logistic
  inequality), and the comparison principle for ODEs used in Sections 1.2, 3 and 5.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MathlibExt.Analysis.ODE.ScalarDelayCharacteristic

/-! ### Characteristic roots -/

/-- **Delay-independent stability of `x'(t) = -c x(t) + a x(t - u)`.** Let `u ≥ 0` and
`|a| < c`. Then every complex root `ζ` of the characteristic equation `ζ + c - a e^{-ζ u} = 0`
has negative real part, for every delay `u ≥ 0`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 3, proof of Lemma 3.1, Case 1. -/
theorem re_neg_of_eq_zero {a c u : ℝ} (hu : 0 ≤ u) (hac : |a| < c) {ζ : ℂ}
    (hζ : ζ + c - a * Complex.exp (-(ζ * u)) = 0) : ζ.re < 0 := by
  -- if `Re ζ ≥ 0`, then `|ζ + c| ≥ Re ζ + c ≥ c > |a| ≥ |a e^{-ζ u}|`
  by_contra hre
  have h0 : 0 ≤ ζ.re := not_lt.1 hre
  have heq : ζ + c = a * Complex.exp (-(ζ * u)) := sub_eq_zero.1 hζ
  have hre' : (-(ζ * (u : ℂ))).re = -(ζ.re * u) := by simp
  have hnorm : ‖(a : ℂ) * Complex.exp (-(ζ * u))‖ ≤ |a| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre']
    calc |a| * Real.exp (-(ζ.re * u)) ≤ |a| * 1 := by
          gcongr
          exact Real.exp_le_one_iff.2 (by nlinarith)
      _ = |a| := mul_one _
  have hc : c ≤ ‖ζ + c‖ := by
    calc c ≤ (ζ + c).re := by simp; linarith
      _ ≤ ‖ζ + c‖ := Complex.re_le_norm _
  rw [heq] at hc
  linarith

/-- **Nonnegative real characteristic root of `x'(t) = -c x(t) + a x(t - u)`.** Let `u ≥ 0` and
`c ≤ a`. Then the characteristic equation `r + c - a e^{-r u} = 0` has a real root `r ≥ 0`:
`r = 0` if `a = c`, and a root `r > 0` if `c < a`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 3, proof of Lemma 3.1, Cases 2 and 3. -/
theorem exists_nonneg_root_of_le {a c u : ℝ} (hu : 0 ≤ u) (hca : c ≤ a) :
    ∃ r : ℝ, 0 ≤ r ∧ r + c - a * Real.exp (-(r * u)) = 0 := by
  rcases hca.lt_or_eq with h | h
  · obtain ⟨r, hr, hroot⟩ :=
      MathlibExt.Analysis.ODE.DelayInstability.exists_pos_root_of_add_pos (a := -c) (b := a)
        hu (by linarith)
    refine ⟨r, hr.le, ?_⟩
    rw [show -(r * u) = -u * r by ring]
    linarith
  · exact ⟨0, le_rfl, by simp [h]⟩

/-- **Stability criterion for `x'(t) = -c x(t) + a x(t - u)`.** Let `u ≥ 0` and `a ≥ 0`.
Every complex root `ζ` of the characteristic equation `ζ + c - a e^{-ζ u} = 0` has
negative real part if and only if `a < c`, whatever the delay `u`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 3, Lemma 3.1 and its proof. -/
theorem forall_re_neg_iff {a c u : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) :
    (∀ ζ : ℂ, ζ + c - a * Complex.exp (-(ζ * u)) = 0 → ζ.re < 0) ↔ a < c := by
  constructor
  · intro h
    by_contra hac
    obtain ⟨r, hr0, hr⟩ := exists_nonneg_root_of_le hu (not_lt.1 hac)
    have hC : ((r : ℂ) + c - a * Complex.exp (-((r : ℂ) * u))) = 0 := by
      have : ((r + c - a * Real.exp (-(r * u)) : ℝ) : ℂ) = 0 := by rw [hr]; simp
      push_cast at this
      exact this
    have := h r hC
    simp only [Complex.ofReal_re] at this
    linarith
  · intro hac ζ hζ
    exact re_neg_of_eq_zero hu (by rwa [abs_of_nonneg ha]) hζ

/-! ### Comparison bounds -/

/-- **Relaxation bound for `f' ≤ K - k f`.** Let `k > 0`, let `f` be continuous on `[t₀, ∞)`,
and let `f` have right derivative `f'(t)` at every `t ≥ t₀` with `f'(t) ≤ K - k f(t)`. Then for
every `t ≥ t₀`,
`f(t) ≤ K / k + max (f(t₀) - K / k) 0 · e^{-k (t - t₀)}`.
In particular `f(t₀) ≤ K / k` gives `f ≤ K / k` on `[t₀, ∞)`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, inequality (1.4) and the comparison
principle for ODEs it invokes. -/
theorem le_of_hasDerivWithinAt_le {f f' : ℝ → ℝ} {t₀ K k : ℝ} (hk : 0 < k)
    (hf : ContinuousOn f (Ici t₀)) (hd : ∀ t, t₀ ≤ t → HasDerivWithinAt f (f' t) (Ici t) t)
    (hle : ∀ t, t₀ ≤ t → f' t ≤ K - k * f t) {t : ℝ} (ht : t₀ ≤ t) :
    f t ≤ K / k + max (f t₀ - K / k) 0 * Real.exp (-(k * (t - t₀))) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M := max (f t₀ - K / k) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hkK : k * (K / k) = K := mul_div_cancel₀ K hk.ne'
  have key := image_le_of_deriv_right_lt_deriv_boundary (a := t₀) (b := t) (f := f) (f' := f')
    (hf.mono Icc_subset_Ici_self) (fun s hs => hd s hs.1)
    (B := fun s => K / k + ε + M * Real.exp (-(k * (s - t₀))))
    (B' := fun s => M * (Real.exp (-(k * (s - t₀))) * (-(k * 1))))
    (by
      simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
      have := le_max_left (f t₀ - K / k) 0
      linarith)
    (fun s => ((((hasDerivAt_id' s).sub_const t₀).const_mul k).neg.exp.const_mul M).const_add
      (K / k + ε))
    (fun s hs heq => by
      have h1 := hle s hs.1
      rw [heq] at h1
      nlinarith [mul_pos hk hε])
    ⟨ht, le_rfl⟩
  linarith

/-- **Eventual upper bound for `f' ≤ g - k f`.** Let `k > 0`, let `f` be continuous on
`[t₀, ∞)`, and let `f` have right derivative `f'(t)` at every `t ≥ t₀` with
`f'(t) ≤ g(t) - k f(t)`, where the forcing `g` is eventually at most `G + ε` for every `ε > 0`.
Then for every `ε > 0`, eventually `f(t) ≤ G / k + ε`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), proofs of Lemma 3.2 and Theorem 1.1 (the comparison
principle for ODEs). -/
theorem eventually_le_of_hasDerivWithinAt_le {f f' g : ℝ → ℝ} {t₀ G k : ℝ} (hk : 0 < k)
    (hf : ContinuousOn f (Ici t₀)) (hd : ∀ t, t₀ ≤ t → HasDerivWithinAt f (f' t) (Ici t) t)
    (hg : ∀ ε > 0, ∀ᶠ t in atTop, g t ≤ G + ε) (hle : ∀ t, t₀ ≤ t → f' t ≤ g t - k * f t)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, f t ≤ G / k + ε := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hg (k * ε / 2) (by positivity))
  set T := max T₁ t₀
  set M := max (f T - (G + k * ε / 2) / k) 0
  have hlin : Tendsto (fun t => k * (t - T)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨T + b / k, fun t ht => by
      have : b / k ≤ t - T := by linarith
      calc b = k * (b / k) := (mul_div_cancel₀ b hk.ne').symm
        _ ≤ k * (t - T) := by gcongr⟩
  have hlim : Tendsto (fun t => M * Real.exp (-(k * (t - T)))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul M
  filter_upwards [hlim.eventually_lt_const (half_pos hε), eventually_ge_atTop T] with t h1 h2
  have hb := le_of_hasDerivWithinAt_le (t₀ := T) (K := G + k * ε / 2) hk
    (hf.mono (Ici_subset_Ici.2 (le_max_right _ _)))
    (fun s hs => hd s ((le_max_right _ _).trans hs))
    (fun s hs => (hle s ((le_max_right _ _).trans hs)).trans
      (by linarith [hT₁ s ((le_max_left _ _).trans hs)])) h2
  have : (G + k * ε / 2) / k = G / k + ε / 2 := by field_simp
  linarith

/-- **Eventual lower bound for `f' ≥ g - k f`.** Let `k > 0`, let `f` be continuous on
`[t₀, ∞)`, and let `f` have right derivative `f'(t)` at every `t ≥ t₀` with
`g(t) - k f(t) ≤ f'(t)`, where the forcing `g` is eventually at least `G - ε` for every `ε > 0`.
Then for every `ε > 0`, eventually `G / k - ε ≤ f(t)`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), proofs of Theorem 1.1 and Lemma 5.1 (the comparison
principle for ODEs). -/
theorem eventually_ge_of_hasDerivWithinAt_ge {f f' g : ℝ → ℝ} {t₀ G k : ℝ} (hk : 0 < k)
    (hf : ContinuousOn f (Ici t₀)) (hd : ∀ t, t₀ ≤ t → HasDerivWithinAt f (f' t) (Ici t) t)
    (hg : ∀ ε > 0, ∀ᶠ t in atTop, G - ε ≤ g t) (hge : ∀ t, t₀ ≤ t → g t - k * f t ≤ f' t)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, G / k - ε ≤ f t := by
  have := eventually_le_of_hasDerivWithinAt_le (f := fun t => -f t) (f' := fun t => -f' t)
    (g := fun t => -g t) (G := -G) hk hf.neg (fun t ht => (hd t ht).neg)
    (fun ε hε => (hg ε hε).mono fun t ht => by linarith) (fun t ht => by linarith [hge t ht]) hε
  filter_upwards [this] with t ht
  rw [neg_div] at ht
  linarith

/-! ### A delayed logistic inequality -/

/-- **Eventual bound under a delayed logistic inequality.** Let `u ≥ 0`, `β > 0` and `c > 0`, and
let `x` be continuous on `[0, ∞)` with right derivative `x'(t)` at every `t ≥ 0`, with `x ≥ 0` on
`[-u, ∞)`, `x ≤ M` on `[0, ∞)`, and
`x'(t) ≤ β (M - x(t)) x(t - u) - c x(t)` for `t ≥ 0`. Then for every `δ > 0`, eventually
`x(t) ≤ max (M - c / β) 0 + δ`; that is, `limsup x ≤ max (M - c / β) 0`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Lemma 3.2 and its proof, with `M = B / μ`,
`c = μ + d`, and `β` the largest transmission rate. -/
theorem eventually_le_of_delayed_logistic {x x' : ℝ → ℝ} {M β c u : ℝ} (hu : 0 ≤ u)
    (hβ : 0 < β) (hc : 0 < c) (hx : ContinuousOn x (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt x (x' t) (Ici t) t) (hnn : ∀ s, -u ≤ s → 0 ≤ x s)
    (hM : ∀ t, 0 ≤ t → x t ≤ M)
    (hle : ∀ t, 0 ≤ t → x' t ≤ β * (M - x t) * x (t - u) - c * x t) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, x t ≤ max (M - c / β) 0 + δ := by
  set m₀ := M - c / β
  set mstar := max m₀ 0
  -- one improvement step: an eventual bound `m` becomes `β M m / (c + β m) + ε`
  have step : ∀ m T : ℝ, 0 ≤ m → 0 ≤ T → (∀ t, T ≤ t → x t ≤ m) → ∀ ε > 0,
      ∃ T' ≥ 0, ∀ t, T' ≤ t → x t ≤ β * M * m / (c + β * m) + ε := by
    intro m T hm hT hTm ε hε
    have hk : 0 < c + β * m := by positivity
    have hev := eventually_le_of_hasDerivWithinAt_le (t₀ := T + u) (g := fun _ => β * M * m)
      (G := β * M * m) hk (hx.mono (Ici_subset_Ici.2 (by linarith)))
      (fun t ht => hd t (by linarith))
      (fun ε hε => Eventually.of_forall fun _ => by linarith) (fun t ht => by
        have h0 : 0 ≤ t := by linarith
        have hxm : x (t - u) ≤ m := hTm _ (by linarith)
        have hxu : 0 ≤ x (t - u) := hnn _ (by linarith)
        have hMx : 0 ≤ β * (M - x t) := mul_nonneg hβ.le (by linarith [hM t h0])
        nlinarith [hle t h0, mul_le_mul_of_nonneg_left hxm hMx]) hε
    obtain ⟨T', hT'⟩ := eventually_atTop.1 hev
    exact ⟨max T' 0, le_max_right _ _, fun t ht => hT' t ((le_max_left _ _).trans ht)⟩
  by_cases hsmall : M ≤ mstar + δ
  · exact eventually_atTop.2 ⟨0, fun t ht => (hM t ht).trans hsmall⟩
  push Not at hsmall
  have hm0 : 0 ≤ mstar := le_max_right _ _
  have hden : 0 < c + β * M := by nlinarith
  set e := β * δ ^ 2 / (c + β * M) / 2 with he
  have he0 : 0 < e := by positivity
  -- the improvement is at least `2 e` on `[mstar + δ, M]`
  have contract : ∀ m, mstar + δ ≤ m → m ≤ M → β * M * m / (c + β * m) + e ≤ m - e := by
    intro m h1 h2
    have hmδ : δ ≤ m := by linarith
    have hm₀ : δ ≤ m - m₀ := by linarith [le_max_left m₀ 0]
    have hk : 0 < c + β * m := by nlinarith
    have hm₀β : β * m₀ = β * M - c := by simp only [m₀]; field_simp
    have hgap : m - β * M * m / (c + β * m) = m * β * (m - m₀) / (c + β * m) := by
      rw [eq_div_iff hk.ne', sub_mul, div_mul_cancel₀ _ hk.ne']
      linear_combination m * hm₀β
    have h3 : β * δ ^ 2 / (c + β * M) ≤ β * δ ^ 2 / (c + β * m) :=
      div_le_div_of_nonneg_left (by positivity) hk (by nlinarith)
    have hmm : δ ^ 2 ≤ m * (m - m₀) := by nlinarith
    have h4 : β * δ ^ 2 / (c + β * m) ≤ m * β * (m - m₀) / (c + β * m) :=
      (div_le_div_iff_of_pos_right hk).2 (by nlinarith)
    have : 2 * e = β * δ ^ 2 / (c + β * M) := by rw [he]; ring
    linarith
  have iter : ∀ n : ℕ, ∃ T ≥ 0, ∀ t, T ≤ t → x t ≤ max (mstar + δ) (M - n * e) := by
    intro n
    induction n with
    | zero => exact ⟨0, le_rfl, fun t ht => by simpa using (hM t ht).trans (le_max_right _ _)⟩
    | succ n ih =>
      obtain ⟨T, hT, hTm⟩ := ih
      set m := max (mstar + δ) (M - n * e)
      have hm1 : mstar + δ ≤ m := le_max_left _ _
      have hm2 : m ≤ M := max_le hsmall.le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      obtain ⟨T', hT', hT'm⟩ := step m T (by linarith) hT hTm e he0
      refine ⟨T', hT', fun t ht => (hT'm t ht).trans ((contract m hm1 hm2).trans ?_)⟩
      rcases le_total (mstar + δ) (M - n * e) with h | h
      · have hm' : m = M - n * e := max_eq_right h
        rw [hm']; push_cast; exact le_max_of_le_right (by linarith)
      · have hm' : m = mstar + δ := max_eq_left h
        rw [hm']; exact le_max_of_le_left (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (M / e)
  obtain ⟨T, -, hT⟩ := iter n
  refine eventually_atTop.2 ⟨T, fun t ht => (hT t ht).trans (max_le le_rfl ?_)⟩
  have : M < n * e := by rwa [div_lt_iff₀ he0] at hn
  linarith

end MathlibExt.Analysis.ODE.ScalarDelayCharacteristic
