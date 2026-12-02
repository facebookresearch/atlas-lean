/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import MathlibExt.Data.Set.Density

/-!
# Relative position and letter frequency

In a binary word with positive frequencies for both letters, the normalized relative position
tends to the difference of their reciprocal frequencies. When both letters occur infinitely
often, each letter's upper and lower frequencies agree with the corresponding limits of the
occurrence index divided by its position, without assuming a limiting frequency.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, pp. 1–36,
  Lemma 28 and Corollary 29 (p. 14), and Corollary 31 (p. 15).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf
-/

namespace MetaMathlibExt

open Filter Topology

private theorem letterCount_tendsto_atTop {w : ℕ → Bool} {α : Bool}
    (h : {i | w i = α}.Infinite) : Tendsto (letterCount w α) atTop atTop := by
  rw [show letterCount w α = _ from funext (letterCount_eq_count w α)]
  exact (Nat.count_monotone _).tendsto_atTop_atTop fun k =>
    ⟨Nat.nth (fun i => w i = α) k, (Nat.count_nth_of_infinite h k).ge⟩

-- The last counted occurrence is inside the prefix; the next one is at or beyond its end.
private theorem letterPosition_letterCount_lt {w : ℕ → Bool} {α : Bool} {m : ℕ}
    (hm : 0 < letterCount w α m) : letterPosition w α (letterCount w α m) < m := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [hn, letterPosition_succ]
  apply Nat.nth_lt_of_lt_count
  rw [← letterCount_eq_count, hn]
  exact Nat.lt_succ_self _

private theorem le_letterPosition_letterCount_succ {w : ℕ → Bool} {α : Bool}
    (h : {i | w i = α}.Infinite) (m : ℕ) : m ≤ letterPosition w α (letterCount w α m + 1) := by
  rw [letterPosition_succ, letterCount_eq_count]
  exact Nat.le_nth_count h m

namespace tendsto_relativePosition_div_of_frequency

private theorem tendsto_letterPosition_div {w : ℕ → Bool} {α : Bool} {d : ℝ} (hd : 0 < d)
    (hfreq : Tendsto (fun m : ℕ => (letterCount w α m : ℝ) / m) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (letterPosition w α n : ℝ) / n) atTop (𝓝 (1 / d)) := by
  let p := fun i => w i = α
  have hinf : (Set.ofPred p).Infinite := by
    apply Nat.infinite_of_hasDensity_pos (α := d) _ hd.ne'
    apply hfreq.congr
    intro m
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat,
      letterCount_eq_count, Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset,
      Finset.coe_filter, Finset.mem_range]
    rw [Set.inter_comm]
    rfl
  -- The prefix ending just after occurrence number n + 1 contains exactly n + 1 copies.
  have hcount (n : ℕ) : letterCount w α (Nat.nth p n + 1) = n + 1 := by
    rw [letterCount_eq_count]
    exact Nat.count_nth_succ_of_infinite hinf n
  have hsub := hfreq.comp ((tendsto_add_atTop_nat 1).comp (Nat.nth_strictMono hinf).tendsto_atTop)
  have hrecip := hsub.inv₀ hd.ne'
  simp only [Function.comp_apply, hcount, inv_div] at hrecip
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa [letterPosition_succ, p, add_div, one_div] using
    hrecip.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end tendsto_relativePosition_div_of_frequency

/-- **Letter frequency and growth of letter positions.** Let $w = \ell_0 \ell_1 \ell_2 \cdots$ be
an infinite word over the letters $a$ and $b$ in which both letters occur infinitely often, and
let $\alpha$ be a letter. Write $\#_\alpha(m)$ for the number of occurrences of $\alpha$ among
$\ell_0, \ldots, \ell_{m-1}$, and for $n \ge 1$ write $p_\alpha(n)$ for the position of the
$n$-th occurrence of $\alpha$ in $w$, counting positions from $0$. Then (a) for every real $d$
with $0 < d \le 1$, $\#_\alpha(m)/m \to d$ as $m \to \infty$ if and only if
$p_\alpha(n)/n \to 1/d$ as $n \to \infty$; and (b) $\#_\alpha(m)/m \to 0$ as $m \to \infty$ if and
only if $p_\alpha(n)/n \to \infty$ as $n \to \infty$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 28
(`jis-2025-25.1.5-lem-28`). -/
public theorem tendsto_letterCount_div_iff_tendsto_letterPosition_div {w : ℕ → Bool}
    (hw : BothLettersInfinite w) (α : Bool) :
    (∀ d : ℝ, 0 < d → d ≤ 1 →
      (Tendsto (fun m : ℕ => (letterCount w α m : ℝ) / m) atTop (𝓝 d) ↔
        Tendsto (fun n : ℕ => (letterPosition w α n : ℝ) / n) atTop (𝓝 (1 / d)))) ∧
      (Tendsto (fun m : ℕ => (letterCount w α m : ℝ) / m) atTop (𝓝 0) ↔
        Tendsto (fun n : ℕ => (letterPosition w α n : ℝ) / n) atTop atTop) := by
  let p : ℕ → Prop := fun i => w i = α
  let t := letterCount w α
  let r (n : ℕ) : ℝ := (letterPosition w α n : ℝ) / n
  have hp : (Set.ofPred p).Infinite := bothLettersInfinite_iff.mp hw α
  have ht : Tendsto t atTop atTop := letterCount_tendsto_atTop hp
  have ht_pos : ∀ᶠ m in atTop, 0 < t m := tendsto_atTop.1 ht 1
  -- Sample just after the (n + 1)-st occurrence to recover its position from the frequency.
  let s (n : ℕ) := Nat.nth p n + 1
  have hs : Tendsto s atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.nth_strictMono hp).tendsto_atTop
  have hs_count (n : ℕ) : t (s n) = n + 1 := by
    dsimp only [t, s]
    rw [letterCount_eq_count, Nat.count_nth_succ_of_infinite hp n]
  have hsample (n : ℕ) : r (n + 1) = ((t (s n) : ℝ) / (s n : ℝ))⁻¹ - 1 / ((n : ℝ) + 1) := by
    rw [inv_div, hs_count]
    simp only [r, s, Nat.cast_add, Nat.cast_one, letterPosition_succ,
      add_div, add_sub_cancel_right]
    rfl
  have hsmall := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- A prefix of length m contains occurrence t m, but not occurrence t m + 1.
  have hlower : ∀ᶠ m in atTop, r (t m) ≤ (m : ℝ) / t m := by
    filter_upwards [ht_pos] with m hm
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (letterPosition_letterCount_lt hm).le) (Nat.cast_nonneg _)
  refine ⟨fun d hd _ => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hfreq
    apply (tendsto_add_atTop_iff_nat 1).mp
    have h := ((hfreq.comp hs).inv₀ hd.ne').sub hsmall
    simpa only [sub_zero, one_div] using h.congr fun n => (hsample n).symm
  · intro hpos
    have hfactor : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [Nat.cast_add, Nat.cast_one, add_div, div_self (Nat.cast_ne_zero.mpr hn)]
    have hupper : ∀ᶠ m : ℕ in atTop,
        (m : ℝ) / t m ≤ r (t m + 1) * (((t m + 1 : ℕ) : ℝ) / t m) := by
      filter_upwards [] with m
      dsimp only [r]
      rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast le_letterPosition_letterCount_succ hp m) (Nat.cast_nonneg _)
    have hu := (hpos.comp ((tendsto_add_atTop_nat 1).comp ht)).mul (hfactor.comp ht)
    rw [mul_one] at hu
    have h := tendsto_of_tendsto_of_tendsto_of_le_of_le' (hpos.comp ht) hu hlower hupper
    simpa only [one_div, inv_inv, inv_div] using h.inv₀ (by positivity : (1 / d : ℝ) ≠ 0)
  · intro hfreq
    have hfreq_pos : ∀ᶠ m in atTop, 0 < (t m : ℝ) / m := by
      filter_upwards [ht_pos, eventually_gt_atTop (0 : ℕ)] with m hm hm'
      exact div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hm')
    have hright : Tendsto (fun m : ℕ => (t m : ℝ) / m) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hfreq, hfreq_pos⟩
    have hrecip := (hright.comp hs).inv_tendsto_nhdsGT_zero
    apply (tendsto_add_atTop_iff_nat 1).mp
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1 : ℝ) hrecip)
    filter_upwards [hsmall.eventually_lt_const zero_lt_one] with n hn
    change ((t (s n) : ℝ) / (s n : ℝ))⁻¹ + (-1) ≤ r (n + 1)
    rw [hsample, ← sub_eq_add_neg]
    exact sub_le_sub_left hn.le _
  · intro hpos
    have h := tendsto_atTop_mono' atTop hlower (hpos.comp ht)
    have hi : Tendsto (fun m : ℕ => ((m : ℝ) / t m)⁻¹) atTop (𝓝 0) := h.inv_tendsto_atTop
    simpa only [inv_div] using hi

open tendsto_relativePosition_div_of_frequency in
/-- **Relative position of a word with given letter frequency.** Let
$w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite word over the letters $a$ and $b$. Let $\#_b(m)$
be the number of letters $b$ among $\ell_0, \ldots, \ell_{m-1}$, and for $n \ge 1$ let
$r(n) = p_b(n) - p_a(n)$, where $p_\alpha(n)$ is the position of the $n$-th occurrence of the
letter $\alpha$ in $w$, counting positions from $0$. If $0 < d < 1$ and $\#_b(m)/m \to d$ as
$m \to \infty$, then $r(n)/n \to 1/d - 1/(1-d)$ as $n \to \infty$.

Such a word contains both letters infinitely often, so no separate hypothesis that both letters
occur infinitely often is needed.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 31
(`jis-2025-25.1.5-cor-31`). -/
public theorem tendsto_relativePosition_div_of_frequency {w : ℕ → Bool} {d : ℝ}
    (hd₀ : 0 < d) (hd₁ : d < 1)
    (hfreq : Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (1 / d - 1 / (1 - d))) := by
  have ha : Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 (1 - d)) := by
    apply (tendsto_const_nhds.sub hfreq).congr'
    filter_upwards [eventually_ne_atTop 0] with m hm
    have h : (letterCount w true m : ℝ) + letterCount w false m = m := by
      exact_mod_cast letterCount_true_add_false w m
    rw [eq_sub_of_add_eq h, sub_div, div_self (Nat.cast_ne_zero.mpr hm)]
  have hbPos := tendsto_letterPosition_div hd₀ hfreq
  have haPos := tendsto_letterPosition_div (sub_pos.mpr hd₁) ha
  simpa [relativePosition_eq_sub, sub_div] using hbPos.sub haPos

/-- **Upper and lower densities of a letter from its position function.** Let $w$ be an infinite
binary word in which both letters occur infinitely often and let $\alpha$ be a letter. Write
$\#_\alpha(m)$ for the number of occurrences of $\alpha$ among the first $m$ letters of $w$, and
$p_\alpha(n)$ for the position (counted from $0$) of the $n$-th occurrence of $\alpha$. Then
$\limsup_{m \to \infty} \#_\alpha(m)/m = \limsup_{n \to \infty} n/p_\alpha(n)$ and
$\liminf_{m \to \infty} \#_\alpha(m)/m = \liminf_{n \to \infty} n/p_\alpha(n)$.

Both sequences are bounded, so these are the classical upper and lower limits in $\mathbb{R}$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 29
(`jis-2025-25.1.5-cor-29`). -/
public theorem limsup_liminf_letterCount_div {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (α : Bool) :
    limsup (fun m : ℕ => (letterCount w α m : ℝ) / m) atTop =
        limsup (fun n : ℕ => (n : ℝ) / letterPosition w α n) atTop ∧
      liminf (fun m : ℕ => (letterCount w α m : ℝ) / m) atTop =
        liminf (fun n : ℕ => (n : ℝ) / letterPosition w α n) atTop := by
  let t := letterCount w α
  let p := letterPosition w α
  let f (m : ℕ) : ℝ := (t m : ℝ) / m
  let g (n : ℕ) : ℝ := (n : ℝ) / p n
  let e (n : ℕ) : ℝ := 1 / (p n : ℝ)
  have hinf := bothLettersInfinite_iff.mp hw α
  have ht : Tendsto t atTop atTop := letterCount_tendsto_atTop hinf
  have hp : Tendsto p atTop atTop := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [p, letterPosition_succ] using (Nat.nth_strictMono hinf).tendsto_atTop
  have he : Tendsto e atTop (𝓝 0) := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hp
  have hp_pos : ∀ᶠ n in atTop, 0 < p n := hp.eventually (eventually_gt_atTop 0)
  have hcount_at (k : ℕ) : t (p (k + 1)) = k := by
    dsimp only [t, p]
    rw [letterPosition_succ, letterCount_eq_count, Nat.count_nth_of_infinite hinf]
  -- The prefix ending at the position of occurrence n leaves that occurrence out.
  have hsample : g =ᶠ[atTop] (f ∘ p) + e := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change ((k + 1 : ℕ) : ℝ) / p (k + 1) =
      (t (p (k + 1)) : ℝ) / p (k + 1) + 1 / p (k + 1)
    rw [hcount_at, Nat.cast_add, Nat.cast_one, add_div]
  -- Any prefix lies between its last counted occurrence and the next one.
  have hupper : f ≤ᶠ[atTop] g ∘ t := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      (hp.comp ht).eventually (eventually_gt_atTop 0)] with m hm hpm
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hpm)
      (by exact_mod_cast (letterPosition_letterCount_lt hm).le)
  let next (m : ℕ) := t m + 1
  have hnext : Tendsto next atTop atTop := (tendsto_add_atTop_nat 1).comp ht
  have hlower : (f ∘ p) ∘ next ≤ᶠ[atTop] f := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    change (t (p (next m)) : ℝ) / p (next m) ≤ (t m : ℝ) / m
    rw [show next m = t m + 1 from rfl, hcount_at]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hm)
      (by exact_mod_cast le_letterPosition_letterCount_succ hinf m)
  have f_lo : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun m => by dsimp [f]; positivity)
  have hf_one (m : ℕ) : f m ≤ 1 := by
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg m)
    have hm : letterCount w α m ≤ m := by rw [letterCount_eq_count]; exact Nat.count_le _
    exact_mod_cast hm
  have f_hi : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hf_one)
  have g_lo : IsBoundedUnder (· ≥ ·) atTop g :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => by dsimp [g]; positivity)
  have g_hi : IsBoundedUnder (· ≤ ·) atTop g := by
    refine isBoundedUnder_of_eventually_le (a := 2) ?_
    filter_upwards [hsample, hp_pos] with n hn hpos
    rw [hn]
    change f (p n) + e n ≤ 2
    have hsmall : e n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hpos) (Nat.cast_nonneg _)
    linarith [hf_one (p n)]
  have s_lo : IsBoundedUnder (· ≥ ·) atTop (f ∘ p) := hp.isBoundedUnder_comp f_lo
  have s_hi : IsBoundedUnder (· ≤ ·) atTop (f ∘ p) := hp.isBoundedUnder_comp f_hi
  constructor
  · apply le_antisymm
    · exact (limsup_le_limsup hupper f_lo.isCobounded_flip (ht.isBoundedUnder_comp g_hi)).trans
        (ht.limsup_comp_le_limsup (ht.isBoundedUnder_comp g_lo).isCobounded_flip g_hi)
    · rw [limsup_congr hsample]
      refine (limsup_add_le s_lo s_hi he.isCoboundedUnder_le he.isBoundedUnder_le).trans ?_
      rw [he.limsup_eq, add_zero]
      exact hp.limsup_comp_le_limsup s_lo.isCobounded_flip f_hi
  · apply le_antisymm
    · refine (hp.liminf_le_liminf_comp s_hi.isCobounded_flip f_lo).trans ?_
      exact liminf_le_liminf (hsample.mono fun n hn => by
        change (f ∘ p) n ≤ g n
        rw [hn]
        exact le_add_of_nonneg_right (by change 0 ≤ e n; dsimp [e]; positivity)) s_lo
        g_hi.isCobounded_flip
    · calc
        liminf g atTop = liminf (e + (f ∘ p)) atTop := by rw [add_comm, liminf_congr hsample]
        _ ≤ liminf (f ∘ p) atTop := by
          simpa only [he.limsup_eq, zero_add] using
            (liminf_add_le he.isBoundedUnder_ge he.isBoundedUnder_le s_lo s_hi.isCobounded_flip)
        _ ≤ liminf ((f ∘ p) ∘ next) atTop :=
          hnext.liminf_le_liminf_comp (hnext.isBoundedUnder_comp s_hi).isCobounded_flip s_lo
        _ ≤ liminf f atTop :=
          liminf_le_liminf hlower (hnext.isBoundedUnder_comp s_lo) f_hi.isCobounded_flip

end MetaMathlibExt
