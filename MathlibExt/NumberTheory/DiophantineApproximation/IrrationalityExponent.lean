/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith

/-!
# Irrationality exponent

The irrationality exponent is the supremum of the real exponents for which there are infinitely
many distinct rational approximations with error strictly less than the reciprocal of the reduced
denominator to that power. We relate this definition to `LiouvilleWith` and give a criterion for
computing the exponent from a sequence of logarithmic denominator and error estimates.

The definition and sequence proof are adapted from the Formal-Math repository's formalization of Daniel
Duverney, Takeshi Kurosawa, and Iekata Shiokawa, *Irrationality exponents of generalized Hone
series* (2020), [arXiv:2001.00297](https://arxiv.org/abs/2001.00297). The definition follows
(1.1), and the sequence criterion is an auxiliary result used in the formalized proof.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology ENNReal NNReal

namespace Real

/-- The irrationality exponent `μ(α)`: the supremum of the exponents `t` for which
`|α − r| < 1/den(r)^t` has infinitely many rational solutions `r` (in `ℝ≥0∞`). -/
def irrationalityExponent (a : ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {t : ℝ | {r : ℚ | |a - (r : ℝ)| <
    1 / (r.den : ℝ) ^ t}.Infinite})

private lemma rational_separation (r s : ℚ) (hrs : r ≠ s) :
    1 / ((r.den : ℝ) * s.den) ≤ |(r : ℝ) - s| := by
  have hr : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hs : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have hi : r.num * (s.den : ℤ) - s.num * (r.den : ℤ) ≠ 0 := by
    intro h
    apply hrs
    apply Rat.eq_iff_mul_eq_mul.2
    exact sub_eq_zero.mp h
  have hnum : (1 : ℝ) ≤ |(r.num : ℝ) * s.den - (s.num : ℝ) * r.den| := by
    exact_mod_cast Int.one_le_abs hi
  have he : (r : ℝ) - s =
      ((r.num : ℝ) * s.den - (s.num : ℝ) * r.den) / ((r.den : ℝ) * s.den) := by
    nth_rw 1 [← Rat.num_div_den r, ← Rat.num_div_den s]
    push_cast
    field_simp
  rw [he, abs_div, abs_of_pos (mul_pos hr hs)]
  exact div_le_div_of_nonneg_right hnum (mul_pos hr hs).le

private lemma rational_den_bound (p q : ℤ) (hq : 0 < q) :
    (((p : ℚ) / q).den : ℝ) ≤ q := by
  have h : (((p : ℚ) / q).den : ℤ) ∣ q := by
    simpa only [Rat.intCast_div_eq_divInt] using Rat.den_dvd p q
  exact_mod_cast Int.le_of_dvd hq h

private lemma rational_separation_repr (r : ℚ) (p q : ℤ) (hq : 0 < q)
    (hne : (r : ℝ) ≠ (p : ℝ) / q) :
    1 / ((r.den : ℝ) * q) ≤ |(r : ℝ) - (p : ℝ) / q| := by
  have hn : r ≠ (p : ℚ) / q := by
    intro h
    apply hne
    exact_mod_cast h
  have hd := rational_den_bound p q hq
  have hpos : (0 : ℝ) < ((p : ℚ) / q).den := by exact_mod_cast Rat.pos _
  calc
    1 / ((r.den : ℝ) * q) ≤ 1 / ((r.den : ℝ) * ((p : ℚ) / q).den) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ |(r : ℝ) - (p : ℝ) / q| := by
      simpa only [Rat.cast_div, Rat.cast_intCast] using rational_separation r _ hn

private lemma finite_bounded_den_approximations (a : ℝ) (t : ℝ) (ht : 0 ≤ t) (B : ℕ) :
    {r : ℚ | r.den ≤ B ∧ |a - (r : ℝ)| < 1 / (r.den : ℝ) ^ t}.Finite := by
  let f : ℚ → ℤ × ℕ := fun r => (r.num, r.den)
  have hinj : Function.Injective f := by
    intro r s h
    have hh : r.num = s.num ∧ r.den = s.den := Prod.mk.inj h
    rw [← Rat.num_div_den r, ← Rat.num_div_den s, hh.1, hh.2]
  let C : ℝ := (|a| + 1) * B
  have hsub : f '' {r : ℚ | r.den ≤ B ∧ |a - (r : ℝ)| < 1 / (r.den : ℝ) ^ t} ⊆
      (Set.Icc ⌈-C⌉ ⌊C⌋) ×ˢ (Set.Icc 0 B) := by
    rintro _ ⟨r, ⟨hd, he⟩, rfl⟩
    have hp : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    have hrpow : (1 : ℝ) ≤ (r.den : ℝ) ^ t := Real.one_le_rpow hp ht
    have he' : |a - (r : ℝ)| < 1 := he.trans_le (by
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hrpow)
    have hr : |(r : ℝ)| ≤ |a| + 1 := by
      calc
        |(r : ℝ)| = |a + ((r : ℝ) - a)| := by ring_nf
        _ ≤ |a| + |(r : ℝ) - a| := abs_add_le _ _
        _ ≤ |a| + 1 := by rw [abs_sub_comm]; linarith
    have hnum : |(r.num : ℝ)| ≤ C := by
      have hm : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
      rw [← hm, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ r.den from hp.trans' (by norm_num))]
      dsimp [C]
      exact mul_le_mul hr (by exact_mod_cast hd) (by positivity) (by positivity)
    refine ⟨⟨?_, ?_⟩, ⟨Nat.zero_le _, hd⟩⟩
    · exact Int.ceil_le.mpr (abs_le.mp hnum).1
    · exact Int.le_floor.mpr (abs_le.mp hnum).2
  exact (((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hsub).of_finite_image hinj.injOn

private lemma finite_approximations_of_eventual (a t : ℝ) (ht : 0 ≤ t)
    (h : ∀ᶠ b : ℕ in atTop, ∀ r : ℚ, r.den = b →
      ¬ |a - (r : ℝ)| < 1 / (r.den : ℝ) ^ t) :
    {r : ℚ | |a - (r : ℝ)| < 1 / (r.den : ℝ) ^ t}.Finite := by
  obtain ⟨B, hB⟩ := h.exists_forall_of_atTop
  apply (finite_bounded_den_approximations a t ht B).subset
  intro r hr
  refine ⟨?_, hr⟩
  by_contra hn
  exact hB r.den (by omega) r rfl hr

private lemma infinite_approximations_of_sequence {a t : ℝ} {r : ℕ → ℚ}
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    (hne : ∀ᶠ n in atTop, (r n : ℝ) ≠ a)
    (hgood : ∃ᶠ n in atTop, |a - (r n : ℝ)| < 1 / ((r n).den : ℝ) ^ t) :
    {q : ℚ | |a - (q : ℝ)| < 1 / (q.den : ℝ) ^ t}.Infinite := by
  intro hf
  have hav : ∀ᶠ n in atTop, ∀ q ∈ {q : ℚ | |a - (q : ℝ)| < 1 / (q.den : ℝ) ^ t}, r n ≠ q := by
    apply hf.eventually_all.2
    intro q hq
    by_cases hqa : (q : ℝ) = a
    · filter_upwards [hne] with n hn he
      apply hn
      simpa [he] using hqa
    · have hh := hr.eventually_ne (Ne.symm hqa)
      filter_upwards [hh] with n hn he
      apply hn
      exact congrArg (fun s : ℚ => (s : ℝ)) he
  obtain ⟨n, hn, hg⟩ := (hav.and_frequently hgood).exists
  exact hn (r n) hg rfl

/-- The irrationality exponent is at most `M` if every exponent above `M` admits only
finitely many rational approximations. -/
theorem irrationalityExponent_le_of_finite {a : ℝ} {M : ℝ≥0∞}
    (h : ∀ t : ℝ, M < ENNReal.ofReal t →
      {r : ℚ | |a - (r : ℝ)| < 1 / (r.den : ℝ) ^ t}.Finite) :
    irrationalityExponent a ≤ M := by
  apply sSup_le
  rintro _ ⟨t, ht, rfl⟩
  by_contra hh
  exact ht (h t (lt_of_not_ge hh))

/-- The irrationality exponent is at least `M` if every positive exponent below `M` admits
infinitely many rational approximations. -/
theorem le_irrationalityExponent_of_infinite {a : ℝ} {M : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < M →
      {r : ℚ | |a - (r : ℝ)| < 1 / (r.den : ℝ) ^ t}.Infinite) :
    M ≤ irrationalityExponent a := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  by_cases hzero : r = 0
  · simp [hzero]
  · have hp : 0 < (r : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hzero)
    apply le_sSup
    exact ⟨(r : ℝ), h _ hp (by simpa using hr), by simp⟩

private lemma infinite_approximations_of_liouvilleWith {a p t : ℝ}
    (h : LiouvilleWith p a) (ht : 0 < t) (htp : t < p) :
    {r : ℚ | |a - (r : ℝ)| < 1 / (r.den : ℝ) ^ t}.Infinite := by
  intro hfinite
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ t) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ t) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hpow
  have hav : ∀ᶠ n : ℕ in atTop,
      ∀ r ∈ {r : ℚ | |a - (r : ℝ)| < 1 / (r.den : ℝ) ^ t},
        (r : ℝ) = a ∨ 1 / (n : ℝ) ^ t < |a - (r : ℝ)| := by
    apply hfinite.eventually_all.2
    intro r _
    by_cases hr : (r : ℝ) = a
    · exact Eventually.of_forall fun _ => Or.inl hr
    · exact (hsmall.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hr)))).mono
        fun _ hn => Or.inr hn
  obtain ⟨n, ⟨havoid, hn⟩, m, hne, happ⟩ :=
    ((hav.and (eventually_gt_atTop 0)).and_frequently (h.frequently_lt_rpow_neg htp)).exists
  let r : ℚ := (m : ℚ) / (n : ℤ)
  have hr : (r : ℝ) = (m : ℝ) / n := by
    change (((m : ℚ) / (n : ℤ) : ℚ) : ℝ) = _
    rw [Rat.intCast_div_eq_divInt, Rat.cast_divInt, Int.cast_natCast]
  have hd : (r.den : ℝ) ≤ n := by
    simpa only [r, Int.cast_natCast] using rational_den_bound m (n : ℤ) (by exact_mod_cast hn)
  rw [← hr, Real.rpow_neg (Nat.cast_nonneg n), ← one_div] at happ
  have hmem : r ∈ {r : ℚ | |a - (r : ℝ)| < 1 / (r.den : ℝ) ^ t} :=
    happ.trans_le (one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) hd ht.le))
  exact ((havoid r hmem).resolve_left (by simpa only [hr] using Ne.symm hne)).not_gt happ

/-- A Liouville bound at exponent `p` gives a lower bound on the irrationality exponent. -/
theorem _root_.LiouvilleWith.le_irrationalityExponent {a p : ℝ} (h : LiouvilleWith p a) :
    ENNReal.ofReal p ≤ irrationalityExponent a := by
  apply le_irrationalityExponent_of_infinite
  intro t ht htp
  have hp : 0 < p := ENNReal.ofReal_pos.mp (zero_le.trans_lt htp)
  exact infinite_approximations_of_liouvilleWith h ht ((ENNReal.ofReal_lt_ofReal_iff hp).1 htp)

private lemma liouvilleWith_of_infinite_approximations {a t : ℝ} (ht : 0 ≤ t)
    (h : {r : ℚ | |a - (r : ℝ)| < 1 / (r.den : ℝ) ^ t}.Infinite) : LiouvilleWith t a := by
  refine ⟨1, frequently_atTop.2 fun N => ?_⟩
  have heq : {r : ℚ | (r : ℝ) = a}.Finite :=
    (show {r : ℚ | (r : ℝ) = a}.Subsingleton from
      fun _ hx _ hy => Rat.cast_injective (hx.trans hy.symm)).finite
  obtain ⟨r, hgood, hnot⟩ :=
    h.exists_notMem_finite ((finite_bounded_den_approximations a t ht N).union heq)
  have hden : N ≤ r.den := le_of_lt (lt_of_not_ge fun hb => hnot (Or.inl ⟨hb, hgood⟩))
  have hne : (r : ℝ) ≠ a := fun h => hnot (Or.inr h)
  change |a - (r : ℝ)| < 1 / (r.den : ℝ) ^ t at hgood
  exact ⟨r.den, hden, r.num, by simpa only [← Rat.cast_def] using hne.symm,
    by simpa only [← Rat.cast_def] using hgood⟩

/-- Every real exponent strictly below the irrationality exponent satisfies the Liouville
condition. The statement applies also to rational inputs. -/
theorem liouvilleWith_of_lt_irrationalityExponent {a p : ℝ}
    (h : ENNReal.ofReal p < irrationalityExponent a) : LiouvilleWith p a := by
  obtain ⟨_, ⟨t, ht, rfl⟩, hpt⟩ := lt_sSup_iff.mp h
  have htpos : 0 < t := ENNReal.ofReal_pos.mp (zero_le.trans_lt hpt)
  exact (liouvilleWith_of_infinite_approximations htpos.le ht).mono
    ((ENNReal.ofReal_lt_ofReal_iff htpos).1 hpt).le

/-- Taking the supremum over Mathlib's `LiouvilleWith` exponents gives the same value. -/
theorem irrationalityExponent_eq_sSup_liouvilleWith (a : ℝ) :
    irrationalityExponent a = sSup (ENNReal.ofReal '' {p : ℝ | LiouvilleWith p a}) := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (sSup_le ?_)
  · obtain ⟨p, _, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
    exact h₁.not_ge (le_sSup ⟨p, liouvilleWith_of_lt_irrationalityExponent h₂, rfl⟩)
  · rintro _ ⟨p, hp, rfl⟩
    exact LiouvilleWith.le_irrationalityExponent hp

private lemma exp_tendsto_zero_of_log {f g : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, f n ≠ 0) (hg : Tendsto g atTop atTop)
    (h : ∀ᶠ n in atTop, Real.log |f n| ≤ -g n) :
    Tendsto f atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun n => Real.exp (-g n))
  · filter_upwards [hf, h] with n hn hh
    simpa only [Real.norm_eq_abs] using (Real.log_le_iff_le_exp (abs_pos.mpr hn)).1 hh
  · exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)

private lemma log_error_lt {a b t : ℝ} (hb : 0 < b) (ha : a ≠ 0)
    (h : Real.log |a| < -t * Real.log b) : |a| < 1 / b ^ t := by
  rw [Real.rpow_def_of_pos hb, one_div, ← Real.exp_neg]
  apply (Real.log_lt_iff_lt_exp (abs_pos.mpr ha)).1
  convert h using 1
  ring

private lemma log_error_ge {a b t : ℝ} (hb : 0 < b) (ha : a ≠ 0)
    (h : -t * Real.log b ≤ Real.log |a|) : 1 / b ^ t ≤ |a| := by
  rw [Real.rpow_def_of_pos hb, one_div, ← Real.exp_neg]
  apply (Real.le_log_iff_exp_le (abs_pos.mpr ha)).1
  convert h using 1
  ring

private lemma bracket_sequence {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (N : ℕ) {z : ℝ} (hz : A N ≤ z) :
    ∃ n, N ≤ n ∧ A n ≤ z ∧ z < A (n + 1) := by
  classical
  have hex : ∃ k, z < A (N + k) := by
    obtain ⟨k, hk⟩ := ((hA.eventually_gt_atTop z).and (eventually_ge_atTop N)).exists
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk.2
    exact ⟨j, hk.1⟩
  let k := Nat.find hex
  have hk : z < A (N + k) := Nat.find_spec hex
  have hk0 : k ≠ 0 := by intro he; simp only [he, Nat.add_zero] at hk; linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨N + j, by omega, ?_, by simpa [hj, Nat.add_assoc] using hk⟩
  by_contra hh
  have : k ≤ j := Nat.find_min' hex (lt_of_not_ge hh)
  omega

private lemma log_approximation_exclusion (a t s e U V : ℝ) (p q : ℤ) (b : ℕ)
    (ht : 2 < t) (he : 0 < e) (hc : 0 < 1 - 4 * e)
    (hg : s + e < t * (1 - 4 * e))
    (hg' : 1 + 2 * e < (t - 1) * (1 - 4 * e))
    (hU : 0 < U) (hUV : U ≤ V) (hs : U + V < s * U)
    (hq : 0 < q) (hb : 0 < b) (hne : a - (p : ℝ) / q ≠ 0)
    (hd : Real.log (q : ℝ) ≤ (1 + e) * U)
    (heu : Real.log |a - (p : ℝ) / q| ≤ -U - V + e * U)
    (hel : -U - V - e * U ≤ Real.log |a - (p : ℝ) / q|)
    (hlo : (1 - 4 * e) * U ≤ Real.log (b : ℝ))
    (hhi : Real.log (b : ℝ) < (1 - 4 * e) * V)
    (hlog2 : Real.log 2 < e * U) :
    ∀ z : ℚ, z.den = b → ¬ |a - (z : ℝ)| < 1 / (z.den : ℝ) ^ t := by
  intro z hz hgood
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hnear : |a - (p : ℝ) / q| < 1 / (2 * (b : ℝ) * q) := by
    have H : Real.log |a - (p : ℝ) / q| < -Real.log (2 * (b : ℝ) * q) := by
      rw [Real.log_mul (by positivity : (2 * (b : ℝ)) ≠ 0) hqpos.ne',
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hbpos.ne']
      nlinarith only [heu, hd, hhi, hlog2, mul_nonneg he.le (sub_nonneg.mpr hUV),
        mul_pos he hU]
    have hh := log_error_lt (show (0 : ℝ) < 2 * (b : ℝ) * q by positivity)
      hne (t := 1) (by simpa using H)
    simpa using hh
  by_cases hzr : (z : ℝ) = (p : ℝ) / q
  · have hlower : 1 / (b : ℝ) ^ t ≤ |a - (p : ℝ) / q| := by
      apply log_error_ge hbpos hne
      have H1 := mul_le_mul_of_nonneg_left hlo (show 0 ≤ t by linarith)
      have H2 := mul_le_mul_of_nonneg_right hg.le hU.le
      nlinarith only [H1, H2, hel, hs]
    rw [hz, hzr] at hgood
    exact (not_lt_of_ge hlower) hgood
  · have hsep : 1 / ((b : ℝ) * q) ≤ |(z : ℝ) - (p : ℝ) / q| := by
      simpa only [hz] using rational_separation_repr z p q hq hzr
    have htri : |(z : ℝ) - (p : ℝ) / q| ≤ |a - (z : ℝ)| + |a - (p : ℝ) / q| := by
      calc
        |(z : ℝ) - (p : ℝ) / q| = |((z : ℝ) - a) + (a - (p : ℝ) / q)| := by ring_nf
        _ ≤ |(z : ℝ) - a| + |a - (p : ℝ) / q| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm (z : ℝ) a]
    have hhalf : 1 / (2 * (b : ℝ) * q) ≤ |a - (z : ℝ)| := by
      have hh : 1 / ((b : ℝ) * q) = 2 * (1 / (2 * (b : ℝ) * q)) := by field_simp
      rw [hh] at hsep
      linarith only [hsep, htri, hnear]
    have hbnd : 1 / (b : ℝ) ^ t ≤ 1 / (2 * (b : ℝ) * q) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [Real.rpow_def_of_pos hbpos]
      apply (Real.log_le_iff_le_exp (by positivity)).1
      rw [Real.log_mul (by positivity : (2 * (b : ℝ)) ≠ 0) hqpos.ne',
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hbpos.ne']
      have H1 := mul_le_mul_of_nonneg_left hlo (show 0 ≤ t - 1 by linarith)
      have H2 := mul_le_mul_of_nonneg_right hg'.le hU.le
      nlinarith only [H1, H2, hlog2, hd]
    rw [hz] at hgood
    exact (not_lt_of_ge (hbnd.trans hhalf)) hgood

private lemma approximation_limsup_ge_two (A : ℕ → ℝ)
    (hA : Tendsto A atTop atTop) (hmono : ∀ᶠ n in atTop, A n ≤ A (n + 1)) :
    (2 : ℝ≥0∞) ≤ limsup (fun n => ENNReal.ofReal (1 + A (n + 1) / A n)) atTop := by
  have hf : ∀ᶠ n in atTop, (2 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + A (n + 1) / A n) := by
    filter_upwards [hmono, hA.eventually_gt_atTop 0] with n hn hp
    have hh : (2 : ℝ) ≤ 1 + A (n + 1) / A n := by
      have := (le_div_iff₀ hp).2 (show 1 * A n ≤ A (n + 1) by simpa using hn)
      linarith
    simpa using ENNReal.ofReal_le_ofReal hh
  exact le_limsup_of_frequently_le hf.frequently

private lemma approximation_exponent_upper (a : ℝ) (p q : ℕ → ℤ) (A : ℕ → ℝ)
    (hA : Tendsto A atTop atTop)
    (hmono : ∀ᶠ n in atTop, A n ≤ A (n + 1))
    (hq : ∀ᶠ n in atTop, 0 < q n)
    (hne : ∀ᶠ n in atTop, a - (p n : ℝ) / q n ≠ 0)
    (hD : (fun n => Real.log (q n : ℝ) - A n) =o[atTop] A)
    (hE : (fun n => Real.log |a - (p n : ℝ) / q n| + A n + A (n + 1)) =o[atTop] A) :
    irrationalityExponent a ≤
      limsup (fun n => ENNReal.ofReal (1 + A (n + 1) / A n)) atTop := by
  let M := limsup (fun n => ENNReal.ofReal (1 + A (n + 1) / A n)) atTop
  have hM : (2 : ℝ≥0∞) ≤ M := approximation_limsup_ge_two A hA hmono
  apply irrationalityExponent_le_of_finite
  · intro t ht
    have ht0 : 0 < t := ENNReal.ofReal_pos.mp (lt_of_le_of_lt (by positivity) ht)
    have ht2 : 2 < t := by
      have := hM.trans_lt ht
      simpa only [← ENNReal.ofReal_ofNat, ENNReal.ofReal_lt_ofReal_iff ht0]
        using this
    obtain ⟨s, hs0, hMs, hst⟩ := ENNReal.lt_iff_exists_real_btwn.1 ht
    have hs2 : 2 < s := by
      have hh := hM.trans_lt hMs
      have hspos : 0 < s := (ENNReal.ofReal_pos.mp (lt_of_le_of_lt (by positivity) hMs))
      simpa only [← ENNReal.ofReal_ofNat, ENNReal.ofReal_lt_ofReal_iff hspos] using hh
    have hst' : s < t := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hst
    let e : ℝ := (t - s) / (16 * (t + 1))
    have he : 0 < e := by dsimp [e]; positivity
    have heq : 16 * (t + 1) * e = t - s := by
      dsimp [e]
      field_simp
    have he1 : e < 1 / 16 := by
      dsimp [e]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hc : 0 < 1 - 4 * e := by linarith
    have hgap : s + e < t * (1 - 4 * e) := by nlinarith
    have hgap' : 1 + 2 * e < (t - 1) * (1 - 4 * e) := by nlinarith
    have hratio : ∀ᶠ n in atTop, 1 + A (n + 1) / A n < s := by
      have hh := eventually_lt_of_limsup_lt hMs
      exact hh.mono fun n hn => (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hn
    obtain ⟨N, hN⟩ := (hmono.and (hq.and (hne.and (hD.bound he |>.and
      (hE.bound he |>.and (hratio.and ((hA.eventually_gt_atTop 0).and
        (hA.eventually_gt_atTop (Real.log 2 / e))))))))).exists_forall_of_atTop
    apply finite_approximations_of_eventual a t (by linarith)
    have hlog : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1,
      hlog.eventually_ge_atTop ((1 - 4 * e) * A N)] with b hb hbl
    intro z hz hgood
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
    obtain ⟨n, hnN, hnlo, hnhi⟩ := bracket_sequence hA N
      ((le_div_iff₀ hc).2 (by simpa [mul_comm] using hbl))
    obtain ⟨hm, hqn, hnen, hdn, hen, hsn, han, hal⟩ := hN n hnN
    have hqpos : (0 : ℝ) < q n := by exact_mod_cast hqn
    simp only [Real.norm_eq_abs, abs_of_pos han] at hdn hen
    have hDupper : Real.log (q n : ℝ) ≤ (1 + e) * A n := by linarith [(abs_le.mp hdn).2]
    have hEupper : Real.log |a - (p n : ℝ) / q n| ≤ -A n - A (n + 1) + e * A n := by
      linarith [(abs_le.mp hen).2]
    have hElower : -A n - A (n + 1) - e * A n ≤ Real.log |a - (p n : ℝ) / q n| := by
      linarith [(abs_le.mp hen).1]
    have hsum : A n + A (n + 1) < s * A n := by
      have := (div_lt_iff₀ han).1 (show A (n + 1) / A n < s - 1 by linarith)
      nlinarith
    have hlo : (1 - 4 * e) * A n ≤ Real.log (b : ℝ) := by
      have := (le_div_iff₀ hc).1 hnlo
      nlinarith
    have hhi : Real.log (b : ℝ) < (1 - 4 * e) * A (n + 1) := by
      have := (div_lt_iff₀ hc).1 hnhi
      nlinarith
    have hlog2 : Real.log 2 < e * A n := by
      have := (div_lt_iff₀ he).1 hal
      nlinarith
    exact log_approximation_exclusion a t s e (A n) (A (n + 1)) (p n) (q n) b
      ht2 he hc hgap hgap' han hm hsum hqn hb hnen hDupper hEupper hElower
      hlo hhi hlog2 z hz hgood

private lemma approximation_exponent_lower (a : ℝ) (p q : ℕ → ℤ) (A : ℕ → ℝ)
    (hA : Tendsto A atTop atTop)
    (hmono : ∀ᶠ n in atTop, A n ≤ A (n + 1))
    (hq : ∀ᶠ n in atTop, 0 < q n)
    (hne : ∀ᶠ n in atTop, a - (p n : ℝ) / q n ≠ 0)
    (hD : (fun n => Real.log (q n : ℝ) - A n) =o[atTop] A)
    (hE : (fun n => Real.log |a - (p n : ℝ) / q n| + A n + A (n + 1)) =o[atTop] A) :
    limsup (fun n => ENNReal.ofReal (1 + A (n + 1) / A n)) atTop ≤
      irrationalityExponent a := by
  let r : ℕ → ℚ := fun n => (p n : ℚ) / q n
  have hr (n : ℕ) : (r n : ℝ) = (p n : ℝ) / q n := by simp [r]
  have herr : Tendsto (fun n => a - (r n : ℝ)) atTop (𝓝 0) := by
    apply exp_tendsto_zero_of_log
    · simpa only [hr] using hne
    · exact hA
    · filter_upwards [hE.bound (by norm_num : (0 : ℝ) < 1), hmono,
        hA.eventually_gt_atTop 0] with n hn hm hp
      simp only [Real.norm_eq_abs, abs_of_pos hp, one_mul] at hn
      rw [hr]
      linarith [(abs_le.mp hn).2]
  have hrlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a) := by
    have := (tendsto_const_nhds (x := a)).sub herr
    simpa only [sub_sub_cancel, sub_zero] using this
  have hrne : ∀ᶠ n in atTop, (r n : ℝ) ≠ a := by
    filter_upwards [hne] with n hn he
    exact hn (sub_eq_zero.mpr (by simpa only [hr] using he.symm))
  apply le_irrationalityExponent_of_infinite
  · intro t ht htM
    obtain ⟨s, hs0, hts, hsM⟩ := ENNReal.lt_iff_exists_real_btwn.1 htM
    have hs : t < s := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp
      (lt_of_le_of_lt (by positivity) hts))).1 hts
    let e : ℝ := (s - t) / (2 * (t + 1))
    have he : 0 < e := by dsimp [e]; positivity
    have heq : 2 * (t + 1) * e = s - t := by dsimp [e]; field_simp
    have hegap : t * (1 + e) + e < s := by nlinarith
    have hfreq : ∃ᶠ n in atTop, s < 1 + A (n + 1) / A n := by
      have hh := frequently_lt_of_lt_limsup (h := hsM)
      exact hh.mono fun n hn => (ENNReal.ofReal_lt_ofReal_iff (by
        have := ENNReal.ofReal_pos.mp (lt_of_le_of_lt (by positivity) hn)
        exact this)).1 hn
    apply infinite_approximations_of_sequence hrlim hrne
    apply (hfreq.and_eventually ((hD.bound he).and ((hE.bound he).and
      (hq.and (hne.and (hA.eventually_gt_atTop 0)))))).mono
    rintro n ⟨hsn, hdn, hen, hqn, hnen, han⟩
    simp only [Real.norm_eq_abs, abs_of_pos han] at hdn hen
    have hden : Real.log ((r n).den : ℝ) ≤ Real.log (q n : ℝ) := by
      apply Real.log_le_log (by positivity)
      exact rational_den_bound (p n) (q n) hqn
    apply log_error_lt (by positivity) (by simpa only [hr] using hnen)
    have hh := (lt_div_iff₀ han).1 (show s - 1 < A (n + 1) / A n by linarith)
    have hm := mul_le_mul_of_nonneg_left hden ht.le
    have hg := mul_lt_mul_of_pos_right hegap han
    rw [hr]
    nlinarith [(abs_le.mp hdn).2, (abs_le.mp hen).2]

/-- Suppose `Aₙ` tends to infinity and is eventually nondecreasing, and that the integer
denominators `qₙ` are eventually positive. If the approximation errors are eventually nonzero,
`log qₙ = Aₙ + o(Aₙ)`, and `log |a - pₙ/qₙ| = -Aₙ - Aₙ₊₁ + o(Aₙ)`, then the irrationality
exponent of `a` is the extended nonnegative limsup of `1 + Aₙ₊₁ / Aₙ`. The fractions
`pₙ/qₙ` may be unreduced. -/
theorem irrationalityExponent_eq_limsup_of_approximation (a : ℝ) (p q : ℕ → ℤ) (A : ℕ → ℝ)
    (hA : Tendsto A atTop atTop)
    (hmono : ∀ᶠ n in atTop, A n ≤ A (n + 1))
    (hq : ∀ᶠ n in atTop, 0 < q n)
    (hne : ∀ᶠ n in atTop, a - (p n : ℝ) / q n ≠ 0)
    (hD : (fun n => Real.log (q n : ℝ) - A n) =o[atTop] A)
    (hE : (fun n => Real.log |a - (p n : ℝ) / q n| + A n + A (n + 1)) =o[atTop] A) :
    irrationalityExponent a =
      limsup (fun n => ENNReal.ofReal (1 + A (n + 1) / A n)) atTop :=
  le_antisymm (approximation_exponent_upper a p q A hA hmono hq hne hD hE)
    (approximation_exponent_lower a p q A hA hmono hq hne hD hE)

end Real
