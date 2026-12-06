/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import MathlibExt.Combinatorics.Words.RelativePositionFrequency


/-!
# Frequency from the growth of relative position in binary words

For an infinite binary word containing infinitely many occurrences of both letters,
convergence of normalized relative position in `EReal` implies convergence of the frequency
of `b`. For finite nonzero limits, complementary upper and lower frequencies force
convergence; occurrence-position bounds handle zero and infinite limits.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Proposition 33
  (p. 15) (`jis-2025-25.1.5-prop-33`); Proposition 3.9 of the preprint arXiv:2410.12173v1.
-/

open Filter Topology

namespace MetaMathlibExt

private theorem positions_straddle {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (k : ℕ) :
    min (letterPosition w true (k + 1)) (letterPosition w false (k + 1)) ≤ 2 * k ∧
    2 * k + 1 ≤ max (letterPosition w true (k + 1)) (letterPosition w false (k + 1)) := by
  classical
  have ht := hw.1
  have hf := hw.2
  have hsum := letterCount_true_add_false w (2 * k + 1)
  simp only [letterCount_eq_count] at hsum
  simp only [letterPosition_succ]
  constructor
  · by_contra! h
    have ha := (Nat.count_le_iff_le_nth ht).mpr (by omega :
      2 * k + 1 ≤ Nat.nth (fun i => w i = true) k)
    have hb := (Nat.count_le_iff_le_nth hf).mpr (by omega :
      2 * k + 1 ≤ Nat.nth (fun i => w i = false) k)
    omega
  · by_contra! h
    have ha := (Nat.lt_nth_iff_count_lt ht).mpr (by omega :
      Nat.nth (fun i => w i = true) k < 2 * k + 1)
    have hb := (Nat.lt_nth_iff_count_lt hf).mpr (by omega :
      Nat.nth (fun i => w i = false) k < 2 * k + 1)
    omega

private theorem position_bounds {w : ℕ → Bool} (hw : BothLettersInfinite w)
    {n : ℕ} (hn : 0 < n) :
    |(letterPosition w true n : ℝ) - 2 * n| ≤ |(relativePosition w n : ℝ)| + 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := positions_straddle hw k
  have hs : (relativePosition w (k + 1) : ℝ) =
      (letterPosition w false (k + 1) : ℝ) - letterPosition w true (k + 1) := by
    simp [relativePosition_eq_sub]
  have h₁ : min (letterPosition w true (k + 1) : ℝ)
      (letterPosition w false (k + 1)) ≤ 2 * k := by exact_mod_cast h.1
  have h₂ : 2 * (k : ℝ) + 1 ≤ max (letterPosition w true (k + 1) : ℝ)
      (letterPosition w false (k + 1)) := by exact_mod_cast h.2
  rw [hs, abs_le]
  simp only [Nat.cast_succ]
  have h₃ := le_abs_self (relativePosition w (k + 1) : ℝ)
  have h₄ := neg_le_abs (relativePosition w (k + 1) : ℝ)
  rw [hs] at h₃ h₄
  rcases le_total (letterPosition w true (k + 1)) (letterPosition w false (k + 1)) with h | h
  · have h' : (letterPosition w true (k + 1) : ℝ) ≤ letterPosition w false (k + 1) := by
      exact_mod_cast h
    rw [min_eq_left h'] at h₁
    rw [max_eq_right h'] at h₂
    constructor <;> linarith
  · have h' : (letterPosition w false (k + 1) : ℝ) ≤ letterPosition w true (k + 1) := by
      exact_mod_cast h
    rw [min_eq_right h'] at h₁
    rw [max_eq_left h'] at h₂
    constructor <;> linarith

private theorem reciprocal_extrema (u : ℕ → ℝ)
    (hlo : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ u n)
    (hhi : IsBoundedUnder (· ≤ ·) atTop u) :
    limsup (fun n => 1 / u n) atTop = 1 / liminf u atTop ∧
    liminf (fun n => 1 / u n) atTop = 1 / limsup u atTop := by
  let f : ℝ → ℝ := fun x => 1 / max (1 / 2) x
  have hu : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of_eventually_ge hlo
  have ha : (1 / 2 : ℝ) ≤ liminf u atTop := le_liminf_of_le hhi.isCobounded_flip hlo
  have hA : (1 / 2 : ℝ) ≤ limsup u atTop := ha.trans (liminf_le_limsup hhi hu)
  have hf : Antitone f := fun a b hab =>
    one_div_le_one_div_of_le (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      (max_le_max_left _ hab)
  have hmx (x : ℝ) : 0 < max (1 / 2 : ℝ) x :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc : Continuous f :=
    (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).div
      ((continuous_const : Continuous (fun _ : ℝ => (1 / 2 : ℝ))).max continuous_id)
      (fun x => (hmx x).ne')
  have he : f ∘ u =ᶠ[atTop] (fun n => 1 / u n) := by
    filter_upwards [hlo] with n hn
    simp only [Function.comp_apply, f, max_eq_right hn]
  constructor
  · rw [← limsup_congr he, ← hf.map_liminf_of_continuousAt u hc.continuousAt
      hhi.isCobounded_flip hu]
    simp only [f, max_eq_right ha]
  · rw [← liminf_congr he, ← hf.map_limsup_of_continuousAt u hc.continuousAt
      hhi hu.isCobounded_flip]
    simp only [f, max_eq_right hA]

private theorem extrema_add_limit (u r : ℕ → ℝ) {x : ℝ}
    (hu : IsBoundedUnder (· ≤ ·) atTop u) (hl : IsBoundedUnder (· ≥ ·) atTop u)
    (hr : Tendsto r atTop (𝓝 x)) :
    limsup (u + r) atTop = limsup u atTop + x ∧
    liminf (u + r) atTop = liminf u atTop + x := by
  constructor
  · apply le_antisymm
    · simpa only [hr.limsup_eq] using
        limsup_add_le hl hu hr.isCoboundedUnder_le hr.isBoundedUnder_le
    · simpa only [hr.liminf_eq] using
        le_limsup_add hu hl.isCobounded_flip hr.isBoundedUnder_le hr.isBoundedUnder_ge
  · apply le_antisymm
    · have h := liminf_add_le hr.isBoundedUnder_ge hr.isBoundedUnder_le hl hu.isCobounded_flip
      simpa only [hr.limsup_eq, add_comm] using h
    · simpa only [hr.liminf_eq] using
        le_liminf_add hl hu hr.isBoundedUnder_ge hr.isCoboundedUnder_ge

private theorem normalized_bound {w : ℕ → Bool} (hw : BothLettersInfinite w)
    {n : ℕ} (hn : 0 < n) :
    |(letterPosition w true n : ℝ) / n - 2| ≤
      |(relativePosition w n : ℝ) / n| + 2 / n := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h := div_le_div_of_nonneg_right (position_bounds hw hn) (Nat.cast_nonneg n)
  have he : |(letterPosition w true n : ℝ) / n - 2| =
      |(letterPosition w true n : ℝ) - 2 * n| / n := by
    calc
      _ = |((letterPosition w true n : ℝ) - 2 * n) / n| := by
        congr 1
        field_simp
      _ = _ := by rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [he, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  simpa only [add_div] using h

private theorem ratio_lower {w : ℕ → Bool} (hw : BothLettersInfinite w) (α : Bool) :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (letterPosition w α n : ℝ) / n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnat := (Nat.nth_strictMono (bothLettersInfinite_iff.mp hw α)).id_le (n - 1)
  change n - 1 ≤ letterPosition w α n at hnat
  have h : (n : ℝ) ≤ (letterPosition w α n : ℝ) + 1 := by
    exact_mod_cast (by omega : n ≤ letterPosition w α n + 1)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr
  linarith

private theorem complementary_limit {w : ℕ → Bool} {d : ℝ}
    (h : Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 d)) :
    Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 (1 - d)) := by
  apply (tendsto_const_nhds.sub h).congr'
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hs : (letterCount w true m : ℝ) + letterCount w false m = m := by
    exact_mod_cast letterCount_true_add_false w m
  rw [eq_sub_of_add_eq' hs, sub_div, div_self (Nat.cast_ne_zero.mpr hm)]

private theorem zero_limit {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h : Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 (1 / 2)) := by
  have hz := h.abs.add ((tendsto_const_nhds (x := (2 : ℝ))).mul
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  simp only [abs_zero, mul_zero, zero_add] at hz
  have hp : Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 2) := by
    have hl := (tendsto_const_nhds (x := (2 : ℝ))).sub hz
    have hu := (tendsto_const_nhds (x := (2 : ℝ))).add hz
    simp only [sub_zero, add_zero] at hl hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hb := (abs_le.mp (normalized_bound hw hn)).1
      simpa only [mul_one_div] using (by linarith :
        2 - (|(relativePosition w n : ℝ) / n| + 2 / n) ≤
          (letterPosition w true n : ℝ) / n)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hb := (abs_le.mp (normalized_bound hw hn)).2
      simpa only [mul_one_div] using (by linarith :
        (letterPosition w true n : ℝ) / n ≤
          2 + (|(relativePosition w n : ℝ) / n| + 2 / n))
  have ha := ((tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).1
    (1 / 2) (by norm_num) (by norm_num)).mpr (by simpa using hp)
  convert complementary_limit ha using 1; norm_num

private theorem top_limit {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h : Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop atTop) :
    Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 0) := by
  apply (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).2.mpr
  apply tendsto_atTop_mono' atTop _ h
  filter_upwards [] with n
  simp only [relativePosition_eq_sub, Int.cast_sub, Int.cast_natCast, sub_div]
  exact sub_le_self _ (by positivity)

private theorem bot_limit {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h : Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop atBot) :
    Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 1) := by
  have hp : Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_neg_atBot_atTop.comp h)
    filter_upwards [] with n
    change -((relativePosition w n : ℝ) / n) ≤ (letterPosition w true n : ℝ) / n
    simp only [relativePosition_eq_sub, Int.cast_sub, Int.cast_natCast, sub_div, neg_sub]
    exact sub_le_self _ (by positivity)
  have ha := (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).2.mpr hp
  simpa using complementary_limit ha

private theorem finite_frequency_exists {w : ℕ → Bool} (hw : BothLettersInfinite w)
    {x : ℝ} (hx : x ≠ 0)
    (hr : Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 x)) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧
      Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d) := by
  let u : ℕ → ℝ := fun n => (letterPosition w true n : ℝ) / n
  let v : ℕ → ℝ := fun n => (letterPosition w false n : ℝ) / n
  let r : ℕ → ℝ := fun n => (relativePosition w n : ℝ) / n
  let fa : ℕ → ℝ := fun m => (letterCount w true m : ℝ) / m
  let fb : ℕ → ℝ := fun m => (letterCount w false m : ℝ) / m
  have he : v = u + r := by
    funext n
    simp only [v, u, r, Pi.add_apply, relativePosition_eq_sub, Int.cast_sub,
      Int.cast_natCast, sub_div, add_sub_cancel]
  have ulo := ratio_lower hw true
  have vlo := ratio_lower hw false
  have ul : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of_eventually_ge ulo
  have uu : IsBoundedUnder (· ≤ ·) atTop u := by
    refine isBoundedUnder_of_eventually_le (a := |x| + 5) ?_
    filter_upwards [hr.abs.eventually_lt_const (lt_add_one |x|),
      eventually_ge_atTop (1 : ℕ)] with n hn hn'
    have hb := normalized_bound hw (by omega : 0 < n)
    have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    have hsmall : (2 : ℝ) / n ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h := le_abs_self (u n - 2)
    dsimp only [u] at h ⊢
    linarith
  have vu : IsBoundedUnder (· ≤ ·) atTop v := by
    rw [he]
    exact isBoundedUnder_le_add uu hr.isBoundedUnder_le
  let a := liminf u atTop
  let A := limsup u atTop
  have ha : (1 / 2 : ℝ) ≤ a := le_liminf_of_le uu.isCobounded_flip ulo
  have hA : a ≤ A := liminf_le_limsup uu ul
  have hv := extrema_add_limit u r uu ul hr
  rw [← he] at hv
  have hva : (1 / 2 : ℝ) ≤ a + x := by
    rw [← hv.2]
    exact le_liminf_of_le vu.isCobounded_flip vlo
  have hvA : (1 / 2 : ℝ) ≤ A + x := by linarith
  have huinv := reciprocal_extrema u ulo uu
  have hvinv := reciprocal_extrema v vlo vu
  have hfa : limsup fa atTop = 1 / a ∧ liminf fa atTop = 1 / A := by
    constructor
    · rw [(limsup_liminf_letterCount_div hw true).1]
      simpa only [u, one_div, inv_div, a] using huinv.1
    · rw [(limsup_liminf_letterCount_div hw true).2]
      simpa only [u, one_div, inv_div, A] using huinv.2
  have hfb : limsup fb atTop = 1 / (a + x) ∧ liminf fb atTop = 1 / (A + x) := by
    constructor
    · rw [(limsup_liminf_letterCount_div hw false).1]
      simpa only [v, one_div, inv_div, hv.2, a] using hvinv.1
    · rw [(limsup_liminf_letterCount_div hw false).2]
      simpa only [v, one_div, inv_div, hv.1, A] using hvinv.2
  have fbl : IsBoundedUnder (· ≥ ·) atTop fb :=
    isBoundedUnder_of_eventually_ge (a := 0)
      (Eventually.of_forall fun m => by dsimp [fb]; positivity)
  have fbu : IsBoundedUnder (· ≤ ·) atTop fb := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [] with m
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg m)
    exact_mod_cast (by rw [letterCount_eq_count]; exact Nat.count_le _ : letterCount w false m ≤ m)
  have hcomp : fa =ᶠ[atTop] (fun m => 1 - fb m) := by
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hs : (letterCount w true m : ℝ) + letterCount w false m = m := by
      exact_mod_cast letterCount_true_add_false w m
    dsimp only [fa, fb]
    rw [eq_sub_of_add_eq hs, sub_div, div_self (Nat.cast_ne_zero.mpr hm)]
  have eq₁ : 1 / a = 1 - 1 / (A + x) := by
    rw [← hfa.1, limsup_congr hcomp, limsup_const_sub atTop fb 1
      fbu.isCobounded_flip fbl, hfb.2]
  have eq₂ : 1 / A = 1 - 1 / (a + x) := by
    rw [← hfa.2, liminf_congr hcomp, liminf_const_sub atTop fb 1
      fbu fbl.isCobounded_flip, hfb.1]
  have ha0 : 0 < a := by linarith
  have hA0 : 0 < A := by linarith
  have hax : 0 < a + x := by linarith
  have hAx : 0 < A + x := by linarith
  have e₁ : A + x + a = a * (A + x) := by
    field_simp at eq₁
    nlinarith [eq₁]
  have e₂ : a + x + A = A * (a + x) := by
    field_simp at eq₂
    nlinarith [eq₂]
  have hae : a = A := by
    have hp : x * (a - A) = 0 := by nlinarith [e₁, e₂]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hx)
  have hu : Tendsto u atTop (𝓝 A) := tendsto_of_liminf_eq_limsup hae rfl uu ul
  have hvlim : Tendsto v atTop (𝓝 (A + x)) := by
    rw [he]
    exact hu.add hr
  have hd₀ : 0 < 1 / (A + x) := by positivity
  have hd₁ : 1 / (A + x) < 1 := by
    rw [hae] at eq₁
    have hp : 0 < 1 / A := by positivity
    linarith
  refine ⟨1 / (A + x), hd₀, hd₁, ?_⟩
  apply ((tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).1
    (1 / (A + x)) hd₀ hd₁.le).mpr
  simpa only [one_div, inv_inv] using hvlim

private theorem frequency_formula {d x : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1)
    (hx : x ≠ 0) (he : 1 / d - 1 / (1 - d) = x) :
    d = (2 + x - Real.sqrt (4 + x ^ 2)) / (2 * x) := by
  have hd : 0 < 1 - d := sub_pos.mpr hd₁
  have hsquare : (2 + x - 2 * x * d) ^ 2 = 4 + x ^ 2 := by
    rw [← he]
    field_simp
    ring
  have hidentity : 2 + x - 2 * x * d =
      (d ^ 2 + (1 - d) ^ 2) / (d * (1 - d)) := by
    rw [← he]
    field_simp
    ring
  have hnonneg : 0 ≤ 2 + x - 2 * x * d := by
    rw [hidentity]
    positivity
  have hs : Real.sqrt (4 + x ^ 2) = 2 + x - 2 * x * d :=
    (Real.sqrt_eq_iff_mul_self_eq (by positivity) hnonneg).mpr (by nlinarith [hsquare])
  rw [hs]
  field_simp
  ring

@[expose] public section

open Filter Topology in
/-- **The frequency of $b$ from the growth of the relative position.** Let $w$ be an infinite
binary word in which both letters $a$ and $b$ occur infinitely often, let $r$ be its relative
position function, and suppose that $r(n)/n$ converges to $L$ in the extended real line
$[-\infty, \infty]$. Let $\#_b(m)$ be the number of letters $b$ among the first $m$ letters of
$w$. Then $\#_b(m)/m$ converges, and its limit, the frequency of $b$ in $w$, is $0$ if
$L = \infty$, $1$ if $L = -\infty$, $1/2$ if $L = 0$, and
$(2 + L - \sqrt{4 + L^2})/(2L)$ if $L$ is a nonzero real number.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Proposition 33
(`jis-2025-25.1.5-prop-33`). -/
public theorem frequency_of_tendsto_relativePosition_div {w : ℕ → Bool}
    (hw : BothLettersInfinite w) {L : EReal}
    (hL : Tendsto (fun n : ℕ => (((relativePosition w n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 L)) :
    let freqB := fun m : ℕ => (letterCount w false m : ℝ) / m
    (L = ⊤ → Tendsto freqB atTop (𝓝 0)) ∧ (L = ⊥ → Tendsto freqB atTop (𝓝 1)) ∧
      (L = 0 → Tendsto freqB atTop (𝓝 (1 / 2))) ∧
      ∀ x : ℝ, L = x → x ≠ 0 →
        Tendsto freqB atTop (𝓝 ((2 + x - Real.sqrt (4 + x ^ 2)) / (2 * x)))
    := by
  refine ⟨fun htop => ?_, fun hbot => ?_, fun hzero => ?_, fun x hreal hx => ?_⟩
  · exact top_limit hw (EReal.tendsto_coe_nhds_top_iff.mp (htop ▸ hL))
  · exact bot_limit hw (EReal.tendsto_coe_nhds_bot_iff.mp (hbot ▸ hL))
  · exact zero_limit hw (EReal.tendsto_coe.mp (by simpa only [hzero, EReal.coe_zero] using hL))
  · have hr := EReal.tendsto_coe.mp (hreal ▸ hL)
    obtain ⟨d, hd₀, hd₁, hfreq⟩ := finite_frequency_exists hw hx hr
    have he : 1 / d - 1 / (1 - d) = x :=
      tendsto_nhds_unique (tendsto_relativePosition_div_of_frequency hd₀ hd₁ hfreq) hr
    rwa [← frequency_formula hd₀ hd₁ hx he]

end

end MetaMathlibExt
