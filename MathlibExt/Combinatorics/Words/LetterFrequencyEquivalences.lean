/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.TFAE
public import MathlibExt.Combinatorics.Words.RelativePositionFrequency
import Mathlib.Tactic.TFAE

/-!
# Letter frequencies and position growth in binary words

For an infinite binary word in which both letters occur infinitely often and $0 < d < 1$,
the frequency of $b$ being $d$ is equivalent to the frequency of $a$ being $1-d$ and to
each letter's normalized occurrence position tending to the reciprocal of its frequency.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, pp. 1–36,
  Theorem 30 and Lemma 28(a), p. 14.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf
* The complementary-count argument follows `tendsto_relativePosition_div_of_frequency` in
  `MathlibExt.Combinatorics.Words.RelativePositionFrequency`, which also proves Lemma 28.
-/

namespace MetaMathlibExt

open Filter Topology in
/-- **Letter frequencies and the growth of the position functions.** Let $w$ be an infinite
binary word over the letters $a$ and $b$ in which both letters occur infinitely often, and let
$0 < d < 1$. For a letter $\alpha$, let $\#_\alpha(m)$ be the number of letters $\alpha$ among the
first $m$ letters of $w$, and let $p_\alpha(n)$ be the position (counting from $0$) of the $n$-th
occurrence of $\alpha$ in $w$. Then the following are equivalent: $\#_b(m)/m \to d$ as
$m \to \infty$; $\#_a(m)/m \to 1 - d$; $p_b(n)/n \to 1/d$ as $n \to \infty$;
$p_a(n)/n \to 1/(1 - d)$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 30
(`jis-2025-25.1.5-thm-30`). -/
public theorem letter_frequency_tfae {w : ℕ → Bool} (hw : BothLettersInfinite w) {d : ℝ}
    (hd₀ : 0 < d) (hd₁ : d < 1) :
    [Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d),
      Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 (1 - d)),
      Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 (1 / d)),
      Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 (1 / (1 - d)))].TFAE := by
  have hsum : ∀ᶠ m : ℕ in atTop,
      (letterCount w true m : ℝ) / m + (letterCount w false m : ℝ) / m = 1 := by
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    have hcount : letterCount w true m + letterCount w false m = m := by
      simpa [letterCount] using
        (Finset.range m).card_filter_add_card_filter_not (fun i => w i = true)
    rw [← add_div, ← Nat.cast_add, hcount, div_self (Nat.cast_ne_zero.mpr hm)]
  tfae_have 1 → 2 := fun h =>
    (tendsto_const_nhds.sub h).congr' (hsum.mono fun _ hm => (eq_sub_of_add_eq hm).symm)
  tfae_have 2 → 1 := fun h => by
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_sub_cancel] at h'
    exact h'.congr' (hsum.mono fun _ hm => (eq_sub_of_add_eq' hm).symm)
  tfae_have 1 ↔ 3 :=
    (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).1 d hd₀ hd₁.le
  tfae_have 2 ↔ 4 :=
    (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).1 (1 - d)
      (sub_pos.mpr hd₁) (sub_le_self _ hd₀.le)
  tfae_finish

section

open Filter Topology

-- On a constant tail, counts and occurrence positions are affine up to index shifts
-- for the tail letter, whereas for the other letter counts stabilise and positions vanish.
private theorem letter_limits_of_constant_tail {w : ℕ → Bool} {b : Bool} {N : ℕ}
    (h : ∀ n ≥ N, w n = b) (α : Bool) :
    Tendsto (fun m : ℕ => (letterCount w α m : ℝ) / m) atTop (𝓝 (if α = b then 1 else 0)) ∧
    Tendsto (fun n : ℕ => (letterPosition w α n : ℝ) / n) atTop
      (𝓝 (if α = b then 1 else 0)) := by
  let c := letterCount w α N
  have hcount (n : ℕ) : letterCount w α (n + N) = c + if α = b then n else 0 := by
    rw [Nat.add_comm n N, letterCount_eq_count, Nat.count_add, ← letterCount_eq_count]
    by_cases hα : α = b
    · rw [ite_eq_left hα, Nat.count_of_forall
        (fun i _ => (h _ (Nat.le_add_right N i)).trans hα.symm)]
    · rw [ite_eq_right hα, Nat.count_of_forall_not
        (fun i _ hi => hα (hi.symm.trans (h _ (Nat.le_add_right N i))))]
  have hratio (a k : ℕ) : Tendsto (fun n : ℕ => ((n + a : ℕ) : ℝ) / (n + k : ℕ))
      atTop (𝓝 1) := by
    simpa only [Nat.cast_add, one_mul, div_self one_ne_zero, add_comm] using
      tendsto_add_mul_div_add_mul_atTop_nhds (a : ℝ) (k : ℝ) 1 one_ne_zero
  by_cases hα : α = b
  · rw [ite_eq_left hα]
    have hcount' (n : ℕ) : letterCount w α (n + N) = n + c := by
      simpa only [ite_eq_left hα, add_comm] using hcount n
    have hpos (n : ℕ) : letterPosition w α (n + (c + 1)) = n + N := by
      rw [← Nat.add_assoc, letterPosition_succ, ← hcount', letterCount_eq_count]
      exact Nat.nth_count ((h _ (Nat.le_add_left N n)).trans hα.symm)
    exact ⟨(tendsto_add_atTop_iff_nat N).mp (by simpa only [hcount'] using hratio c N),
      (tendsto_add_atTop_iff_nat (c + 1)).mp (by simpa only [hpos] using hratio N (c + 1))⟩
  · rw [ite_eq_right hα]
    have hpos (n : ℕ) : letterPosition w α (n + (N + 1)) = 0 := by
      rw [← Nat.add_assoc, letterPosition_succ]
      exact Nat.nth_of_forall_not fun i hi hw =>
        hα (hw.symm.trans (h i ((Nat.le_add_left N n).trans hi)))
    refine ⟨(tendsto_add_atTop_iff_nat N).mp ?_, (tendsto_add_atTop_iff_nat (N + 1)).mp ?_⟩
    · simp only [hcount, ite_eq_right hα, add_zero]
      exact (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).comp (tendsto_add_atTop_nat N)
    · simp only [hpos, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds

/-- **Letter frequencies and position limits for arbitrary infinite binary words.** Let $w$ be a
one-sided infinite word over $\{a,b\}$ and let $0 < d < 1$. For a letter $\alpha$, let
$C_\alpha(m)$ count its occurrences among the first $m$ letters. For $n \ge 1$, let $p_\alpha(n)$
be the zero-based position of its $n$-th occurrence, or $0$ if it has fewer than $n$ occurrences.
Then the following four assertions are equivalent:

* $C_b(m)/m \to d$ as $m \to \infty$;
* $C_a(m)/m \to 1-d$ as $m \to \infty$;
* $p_b(n)/n \to 1/d$ as $n \to \infty$;
* $p_a(n)/n \to 1/(1-d)$ as $n \to \infty$.

Source: [Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
Substitutions* (Theorem 30, p. 14)][coons2025relativeposition] states the equivalence when both
letters occur infinitely often; the extension to words with a letter of finite occurrence is
proved here using the zero-position convention above. -/
public theorem letter_frequency_tfae_all_words {w : ℕ → Bool} {d : ℝ}
    (hd₀ : 0 < d) (hd₁ : d < 1) :
    [Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d),
      Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 (1 - d)),
      Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 (1 / d)),
      Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 (1 / (1 - d)))].TFAE := by
  by_cases hw : BothLettersInfinite w
  · exact letter_frequency_tfae hw hd₀ hd₁
  rw [bothLettersInfinite_iff] at hw
  obtain ⟨b, hb⟩ := not_forall.mp hw
  obtain ⟨N, hN⟩ := (Set.not_infinite.mp hb).bddAbove
  have htail (n : ℕ) (hn : N + 1 ≤ n) : w n = !b := by
    apply Eq.symm (Bool.not_eq_iff.mpr ?_)
    intro he
    exact (Nat.not_le_of_lt hn) (hN (show n ∈ {i | w i = b} from he.symm))
  have hne (α : Bool) (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      (¬ Tendsto (fun m : ℕ => (letterCount w α m : ℝ) / m) atTop (𝓝 x)) ∧
      (¬ Tendsto (fun n : ℕ => (letterPosition w α n : ℝ) / n) atTop (𝓝 (1 / x))) := by
    have hlimits := letter_limits_of_constant_tail htail α
    by_cases hα : α = !b
    · rw [ite_eq_left hα] at hlimits
      have hrecip : (1 : ℝ) < 1 / x := (lt_div_iff₀ hx).mpr (by simpa only [one_mul] using hx')
      exact ⟨fun hc => hx'.ne (tendsto_nhds_unique hc hlimits.1),
        fun hp => hrecip.ne' (tendsto_nhds_unique hp hlimits.2)⟩
    · rw [ite_eq_right hα] at hlimits
      exact ⟨fun hc => hx.ne' (tendsto_nhds_unique hc hlimits.1),
        fun hp => (one_div_pos.mpr hx).ne' (tendsto_nhds_unique hp hlimits.2)⟩
  obtain ⟨hbc, hbp⟩ := hne false d hd₀ hd₁
  obtain ⟨hac, hap⟩ := hne true (1 - d) (sub_pos.mpr hd₁) (sub_lt_self _ hd₀)
  apply List.tfae_of_forall (b := False)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact iff_false_intro hbc
  · exact iff_false_intro hac
  · exact iff_false_intro hbp
  · exact iff_false_intro hap

end

end MetaMathlibExt
