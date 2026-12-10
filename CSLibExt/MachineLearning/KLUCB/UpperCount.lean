/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLUCB.Basic
public import CSLibExt.MachineLearning.KLUCB.Policy
public import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder

/-!
# KL-UCB: counting the plays of an arm

The plays of an arm by KL-UCB are counted on the reward stacks (`klRun`), and the count is turned
into a bound on the expected number of plays under the canonical bandit model, through
`Bandit.integral_canonicalLaw_eq_integral_detRun`.

## Main statements

* `pullCount_klRun_le`: on any reward stacks, the number of plays of an arm $i$ in the first $n$
  rounds of KL-UCB, bounded in terms of an arm $a$ and two levels $\eta < \theta < 1$.
* `integral_pullCount_klucb_le`: the corresponding bound on the expected number of plays of $i$
  under the canonical bandit model, for any reward laws.

## References

* A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*,
  Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
  Section 6. <https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf>
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open MathlibExt.InformationTheory
open scoped ENNReal unitInterval

namespace Cslib.MachineLearning.KLUCB

variable {k : ℕ}

section Counting

variable (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ)

/- On the stacks, the number of plays of arm `i` in `n` rounds is the number of rounds `t < n`
at which the rule chooses `i`. -/
private theorem pullCount_detRun_eq_card (i : Fin k) :
    ∀ n, pullCount i (detRun f x n) = #{t ∈ range n | f t (detRun f x t) = i}
  | 0 => by simp [pullCount]
  | n + 1 => by
    rw [detRun_succ, pullCount_snoc, pullCount_detRun_eq_card i n, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · simp

private theorem pullCount_detRun_mono (i : Fin k) {t t' : ℕ} (h : t ≤ t') :
    pullCount i (detRun f x t) ≤ pullCount i (detRun f x t') := by
  rw [pullCount_detRun_eq_card, pullCount_detRun_eq_card]
  exact card_le_card (filter_subset_filter _ fun u hu ↦ mem_range.2 ((mem_range.1 hu).trans_le h))

private theorem pullCount_detRun_lt (i : Fin k) {t t' : ℕ} (htt' : t < t')
    (hi : f t (detRun f x t) = i) :
    pullCount i (detRun f x t) < pullCount i (detRun f x t') := by
  have h1 : pullCount i (detRun f x (t + 1)) = pullCount i (detRun f x t) + 1 := by
    rw [detRun_succ, pullCount_snoc]
    simp [hi]
  have := pullCount_detRun_mono f x i (show t + 1 ≤ t' by omega)
  omega

/- Each play of arm `i` is charged either to its round, when `P` holds there, or to the number
of earlier plays of `i`, which differs from one play to the next. -/
private theorem pullCount_detRun_le_card_add_card (i : Fin k) (P Q : ℕ → Prop) [DecidablePred P]
    [DecidablePred Q] (n : ℕ)
    (h : ∀ t < n, f t (detRun f x t) = i → P t ∨ Q (pullCount i (detRun f x t))) :
    pullCount i (detRun f x n) ≤ #{t ∈ range n | P t} + #{s ∈ range n | Q s} := by
  rw [pullCount_detRun_eq_card]
  set S := (range n).filter fun t ↦ f t (detRun f x t) = i with hS
  rw [← card_filter_add_card_filter_not (s := S) P]
  refine add_le_add (card_le_card fun t ht ↦ ?_)
    (card_le_card_of_injOn (fun t ↦ pullCount i (detRun f x t)) ?_ ?_)
  · simp only [hS, mem_filter] at ht ⊢
    exact ⟨ht.1.1, ht.2⟩
  · intro t ht
    have ht' := mem_coe.1 ht
    simp only [hS, mem_filter, mem_range] at ht'
    refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 ((pullCount_le i _).trans_lt ht'.1.1), ?_⟩)
    exact (h t ht'.1.1 ht'.1.2).resolve_left ht'.2
  · intro t₁ ht₁ t₂ ht₂ heq
    have h₁ := mem_coe.1 ht₁
    have h₂ := mem_coe.1 ht₂
    simp only [hS, mem_filter] at h₁ h₂
    rcases lt_trichotomy t₁ t₂ with hlt | heq' | hgt
    · exact absurd heq (pullCount_detRun_lt f x i hlt h₁.1.2).ne
    · exact heq'
    · exact absurd heq.symm (pullCount_detRun_lt f x i hgt h₂.1.2).ne

/- The rounds `t < n` with `(t : ℝ) + 1 ≤ E` number at most `max E 0`. -/
private theorem card_filter_add_one_le (p : ℕ → Prop) [DecidablePred p] (E : ℝ) (n : ℕ) :
    (#{t ∈ range n | p t ∧ (t : ℝ) + 1 ≤ E} : ℝ) ≤ max E 0 := by
  have hsub : (range n).filter (fun t ↦ p t ∧ (t : ℝ) + 1 ≤ E) ⊆ range ⌊E⌋₊ := by
    intro t ht
    have ht' := (mem_filter.1 ht).2.2
    refine mem_range.2 (Nat.lt_of_succ_le (Nat.le_floor ?_))
    push_cast
    exact ht'
  calc (#{t ∈ range n | p t ∧ (t : ℝ) + 1 ≤ E} : ℝ) ≤ (⌊E⌋₊ : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
    _ ≤ max E 0 := by
        rcases le_or_gt 0 E with hE | hE
        · exact (Nat.floor_le hE).trans (le_max_left _ _)
        · rw [Nat.floor_of_nonpos hE.le]
          simp

/- The rounds at which arm `a` has been played `s ≥ 1` times and `t + 1 ≤ E s` are charged to
the count `s`: at most `max (E s) 0` of them for each `s`. -/
private theorem card_filter_le_sum (a : Fin k) (E : ℕ → ℝ) (n : ℕ) :
    (#{t ∈ range n | 1 ≤ pullCount a (detRun f x t) ∧
      (t : ℝ) + 1 ≤ E (pullCount a (detRun f x t))} : ℝ) ≤ ∑ s ∈ Ico 1 n, max (E s) 0 := by
  have hsub : (range n).filter (fun t ↦ 1 ≤ pullCount a (detRun f x t) ∧
      (t : ℝ) + 1 ≤ E (pullCount a (detRun f x t))) ⊆ (Ico 1 n).biUnion fun s ↦
        (range n).filter fun t ↦ pullCount a (detRun f x t) = s ∧ (t : ℝ) + 1 ≤ E s := by
    intro t ht
    obtain ⟨htn, h1, h2⟩ := mem_filter.1 ht
    refine mem_biUnion.2 ⟨pullCount a (detRun f x t), mem_Ico.2 ⟨h1, ?_⟩,
      mem_filter.2 ⟨htn, rfl, h2⟩⟩
    exact (pullCount_le a _).trans_lt (mem_range.1 htn)
  calc (#{t ∈ range n | 1 ≤ pullCount a (detRun f x t) ∧
        (t : ℝ) + 1 ≤ E (pullCount a (detRun f x t))} : ℝ)
      ≤ ∑ s ∈ Ico 1 n, (#{t ∈ range n | pullCount a (detRun f x t) = s ∧
          (t : ℝ) + 1 ≤ E s} : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ s ∈ Ico 1 n, max (E s) 0 :=
        sum_le_sum fun s _ ↦ card_filter_add_one_le (fun t ↦ pullCount a (detRun f x t) = s) (E s) n

/- The plays `s ≥ 1` with `s * d ≤ ofReal B` number at most `B / d.toReal`, for `d ≠ 0` and
`B ≥ 0`. -/
private theorem card_filter_mul_le (d : ℝ≥0∞) (hd : d ≠ 0) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    (#{s ∈ range n | 1 ≤ s ∧ ((s : ℕ) : ℝ≥0∞) * d ≤ ENNReal.ofReal B} : ℝ) ≤ B / d.toReal := by
  by_cases htop : d = ⊤
  · have hempty :
        (range n).filter (fun s ↦ 1 ≤ s ∧ ((s : ℕ) : ℝ≥0∞) * d ≤ ENNReal.ofReal B) = ∅ := by
      refine filter_eq_empty_iff.2 fun s _ hs ↦ ?_
      rw [htop, ENNReal.mul_top (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hs.1))] at hs
      exact ENNReal.ofReal_ne_top (top_le_iff.1 hs.2)
    rw [hempty, htop]
    simp
  have hpos : 0 < d.toReal := ENNReal.toReal_pos hd htop
  have hsub : (range n).filter (fun s ↦ 1 ≤ s ∧ ((s : ℕ) : ℝ≥0∞) * d ≤ ENNReal.ofReal B) ⊆
      Icc 1 ⌊B / d.toReal⌋₊ := by
    intro s hs
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hs
    refine mem_Icc.2 ⟨h1, Nat.le_floor ?_⟩
    rw [le_div_iff₀ hpos]
    have h3 : ENNReal.ofReal ((s : ℝ) * d.toReal) ≤ ENNReal.ofReal B := by
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_le_ofReal_iff hB).1 h3
  calc (#{s ∈ range n | 1 ≤ s ∧ ((s : ℕ) : ℝ≥0∞) * d ≤ ENNReal.ofReal B} : ℝ)
      ≤ (⌊B / d.toReal⌋₊ : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans_eq (by simp)
    _ ≤ B / d.toReal := Nat.floor_le (div_nonneg hB hpos.le)

end Counting

section Index

variable (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ)

/- The pathwise bound for an index rule. The rule `f` has played every arm after `k` rounds, and
from then on it plays an arm whose index `idx (rate) (count) (budget (t + 1))` is largest. The
index is at least every `q` within the budget and, above the rate, at most the candidates within
the budget, and the relative entropy decreases in its first argument below `θ`. -/
private theorem pullCount_detRun_le_of_index (a i : Fin k) {η θ : I} (hηθ : η < θ) (hθ1 : θ < 1)
    (idx : I → ℕ → ℝ → I)
    (hle_of : ∀ (r q : I) (s : ℕ) (b : ℝ),
      (s : ℝ≥0∞) * binaryRelativeEntropy r q ≤ ENNReal.ofReal b → q ≤ idx r s b)
    (hmem : ∀ (r q : I) (s : ℕ) (b : ℝ), r ≤ q → q ≤ idx r s b →
      (s : ℝ≥0∞) * binaryRelativeEntropy r q ≤ ENNReal.ofReal b)
    (hanti : ∀ r : I, r ≤ η → binaryRelativeEntropy η θ ≤ binaryRelativeEntropy r θ)
    (hinit : ∀ t, k ≤ t → ∀ j, 0 < pullCount j (detRun f x t))
    (hmax : ∀ t, k ≤ t → ∀ j,
      idx (stackRate j (pullCount j (detRun f x t)) x) (pullCount j (detRun f x t))
          (budget (t + 1)) ≤
        idx (stackRate (f t (detRun f x t)) (pullCount (f t (detRun f x t)) (detRun f x t)) x)
          (pullCount (f t (detRun f x t)) (detRun f x t)) (budget (t + 1)))
    (n : ℕ) :
    (pullCount i (detRun f x n) : ℝ) ≤ max k 2 +
      max (budget n) 0 / (binaryRelativeEntropy η θ).toReal +
      #{s ∈ Ico 1 n | η < stackRate i s x} +
      ∑ s ∈ Ico 1 n, if stackRate a s x < θ then
        Real.exp (s * (binaryRelativeEntropy (stackRate a s x) θ).toReal) else 0 := by
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    have h1 : (η : ℝ) < ((0 : I) : ℝ) := hηθ
    have h2 : ((0 : I) : ℝ) = 0 := rfl
    linarith [unitInterval.nonneg η]
  have hθ1' : θ ≠ 1 := ne_of_lt hθ1
  have hfin : ∀ r : I, binaryRelativeEntropy r θ ≠ ⊤ := fun r htop ↦ by
    rcases (binaryRelativeEntropy_eq_top_iff r θ).1 htop with h | h
    · exact hθ0 h.1
    · exact hθ1' h.1
  have hd0 : binaryRelativeEntropy η θ ≠ 0 :=
    fun h ↦ (ne_of_lt hηθ) ((binaryRelativeEntropy_eq_zero_iff η θ).1 h)
  set E : ℕ → ℝ := fun s ↦ if stackRate a s x < θ then
    Real.exp (s * (binaryRelativeEntropy (stackRate a s x) θ).toReal) else 0 with hE
  set B := max (budget n) 0 with hB
  -- Each play of `i` is charged to its round or to its count.
  have hplay : ∀ t < n, f t (detRun f x t) = i →
      (t < max k 2 ∨ (1 ≤ pullCount a (detRun f x t) ∧
        (t : ℝ) + 1 ≤ E (pullCount a (detRun f x t)))) ∨
      ((1 ≤ pullCount i (detRun f x t) ∧ (pullCount i (detRun f x t) : ℝ≥0∞) *
          binaryRelativeEntropy η θ ≤ ENNReal.ofReal B) ∨
        (1 ≤ pullCount i (detRun f x t) ∧ η < stackRate i (pullCount i (detRun f x t)) x)) := by
    intro t htn hi
    by_cases hsmall : t < max k 2
    · exact Or.inl (Or.inl hsmall)
    have htk : k ≤ t := le_trans (le_max_left _ _) (not_lt.1 hsmall)
    have ht2 : 2 ≤ t := le_trans (le_max_right _ _) (not_lt.1 hsmall)
    have ha1 : 1 ≤ pullCount a (detRun f x t) := hinit t htk a
    have hi1 : 1 ≤ pullCount i (detRun f x t) := hinit t htk i
    have hlog : Real.log ((t : ℝ) + 1) ≤ budget (t + 1) := by
      have := log_le_budget (t := t + 1) (by omega)
      push_cast at this
      exact this
    have hbn : budget (t + 1) ≤ budget n := budget_mono (by omega) (by omega)
    by_cases hA : θ ≤ idx (stackRate a (pullCount a (detRun f x t)) x)
        (pullCount a (detRun f x t)) (budget (t + 1))
    · right
      have hmx := hmax t htk a
      rw [hi] at hmx
      have hI := hA.trans hmx
      by_cases hr : stackRate i (pullCount i (detRun f x t)) x ≤ η
      · left
        refine ⟨hi1, ?_⟩
        have h1 := hmem _ θ _ _ (hr.trans hηθ.le) hI
        calc (pullCount i (detRun f x t) : ℝ≥0∞) * binaryRelativeEntropy η θ
            ≤ (pullCount i (detRun f x t) : ℝ≥0∞) *
              binaryRelativeEntropy (stackRate i (pullCount i (detRun f x t)) x) θ := by
              gcongr
              exact hanti _ hr
          _ ≤ ENNReal.ofReal (budget (t + 1)) := h1
          _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hbn.trans (le_max_left _ _))
      · exact Or.inr ⟨hi1, not_le.1 hr⟩
    · left
      right
      refine ⟨ha1, ?_⟩
      have hrθ : stackRate a (pullCount a (detRun f x t)) x < θ := by
        by_contra hge
        push Not at hge
        apply hA
        refine hge.trans (hle_of _ _ _ _ ?_)
        rw [(binaryRelativeEntropy_eq_zero_iff _ _).2 rfl, mul_zero]
        exact zero_le
      have hlt := not_le.1 (mt (hle_of _ θ _ (budget (t + 1))) hA)
      rw [← ENNReal.ofReal_toReal (hfin _), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hlt
      have hlt' := (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1
      have hE' : E (pullCount a (detRun f x t)) = Real.exp ((pullCount a (detRun f x t) : ℝ) *
          (binaryRelativeEntropy (stackRate a (pullCount a (detRun f x t)) x) θ).toReal) := by
        simp only [hE, hrθ, ↓reduceIte]
      rw [hE']
      have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      calc (t : ℝ) + 1 = Real.exp (Real.log ((t : ℝ) + 1)) := (Real.exp_log hpos).symm
        _ ≤ _ := Real.exp_le_exp.2 (hlog.trans hlt'.le)
  have hmain := pullCount_detRun_le_card_add_card f x i
    (fun t ↦ t < max k 2 ∨ (1 ≤ pullCount a (detRun f x t) ∧
      (t : ℝ) + 1 ≤ E (pullCount a (detRun f x t))))
    (fun s ↦ (1 ≤ s ∧ ((s : ℕ) : ℝ≥0∞) * binaryRelativeEntropy η θ ≤ ENNReal.ofReal B) ∨
      (1 ≤ s ∧ η < stackRate i s x)) n hplay
  -- The rounds.
  have hP : (#{t ∈ range n | t < max k 2 ∨ (1 ≤ pullCount a (detRun f x t) ∧
      (t : ℝ) + 1 ≤ E (pullCount a (detRun f x t)))} : ℝ) ≤
      ((max k 2 : ℕ) : ℝ) + ∑ s ∈ Ico 1 n, E s := by
    rw [filter_or]
    have h1 : (#{t ∈ range n | t < max k 2} : ℝ) ≤ ((max k 2 : ℕ) : ℝ) := by
      have : (range n).filter (fun t ↦ t < max k 2) ⊆ range (max k 2) :=
        fun t ht ↦ mem_range.2 (mem_filter.1 ht).2
      exact_mod_cast (card_le_card this).trans_eq (card_range _)
    have h2 := card_filter_le_sum f x a E n
    have h3 : ∑ s ∈ Ico 1 n, max (E s) 0 = ∑ s ∈ Ico 1 n, E s := by
      refine sum_congr rfl fun s _ ↦ max_eq_left ?_
      simp only [hE]
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    calc _ ≤ (#((range n).filter (fun t ↦ t < max k 2)) : ℝ) + #((range n).filter (fun t ↦
          1 ≤ pullCount a (detRun f x t) ∧ (t : ℝ) + 1 ≤ E (pullCount a (detRun f x t)))) := by
          exact_mod_cast card_union_le _ _
      _ ≤ ((max k 2 : ℕ) : ℝ) + ∑ s ∈ Ico 1 n, E s := by
          rw [← h3]
          exact add_le_add h1 h2
  -- The counts.
  have hQ : (#{s ∈ range n | (1 ≤ s ∧ ((s : ℕ) : ℝ≥0∞) * binaryRelativeEntropy η θ ≤
      ENNReal.ofReal B) ∨ (1 ≤ s ∧ η < stackRate i s x)} : ℝ) ≤
      B / (binaryRelativeEntropy η θ).toReal + #{s ∈ Ico 1 n | η < stackRate i s x} := by
    rw [filter_or]
    have h2 : (range n).filter (fun s ↦ 1 ≤ s ∧ η < stackRate i s x) =
        (Ico 1 n).filter (fun s ↦ η < stackRate i s x) := by
      ext s
      simp only [mem_filter, mem_range, mem_Ico]
      tauto
    calc _ ≤ (#((range n).filter (fun s ↦ 1 ≤ s ∧ ((s : ℕ) : ℝ≥0∞) * binaryRelativeEntropy η θ ≤
          ENNReal.ofReal B)) : ℝ) + #((range n).filter (fun s ↦ 1 ≤ s ∧ η < stackRate i s x)) := by
          exact_mod_cast card_union_le _ _
      _ ≤ _ := by
          rw [h2]
          exact add_le_add (card_filter_mul_le _ hd0 (le_max_right _ _) n) le_rfl
  calc (pullCount i (detRun f x n) : ℝ)
      ≤ (#{t ∈ range n | t < max k 2 ∨ (1 ≤ pullCount a (detRun f x t) ∧
          (t : ℝ) + 1 ≤ E (pullCount a (detRun f x t)))} : ℝ) +
        #{s ∈ range n | (1 ≤ s ∧ ((s : ℕ) : ℝ≥0∞) * binaryRelativeEntropy η θ ≤
          ENNReal.ofReal B) ∨ (1 ≤ s ∧ η < stackRate i s x)} := by exact_mod_cast hmain
    _ ≤ (((max k 2 : ℕ) : ℝ) + ∑ s ∈ Ico 1 n, E s) +
        (B / (binaryRelativeEntropy η θ).toReal + #{s ∈ Ico 1 n | η < stackRate i s x}) :=
        add_le_add hP hQ
    _ = _ := by
        have hmax2 : ((max k 2 : ℕ) : ℝ) = max (k : ℝ) 2 := by simp
        rw [hmax2]
        ring

end Index

section KLUCB

/-- **Pathwise count of the plays of an arm by KL-UCB.** Let $k \ge 1$, let $x = (x_{m,j})$ be
reward stacks, $x_{m,j}$ being the reward of the $(m+1)$-th play of arm $j \in \{0, \dots, k-1\}$,
and let $N_i(n)$ be the number of plays of arm $i$ in the first $n$ rounds of KL-UCB run on $x$
(`klRun`). For $s \ge 1$ let $\hat p_{j,s}$ be the fraction of the first $s$ entries of the stack
of arm $j$ that equal $1$ (`stackRate`). Let $d$ be the relative entropy of Bernoulli laws in
nats (`MathlibExt.InformationTheory.binaryRelativeEntropy`) and let
$f(n) = \log n + 3 \log \log n$ (`budget`). For all arms $a, i$ and all $\eta < \theta < 1$ in
$[0, 1]$,

$$N_i(n) \le \max(k, 2) + \frac{\max(f(n), 0)}{d(\eta, \theta)} + A_n + B_n,$$

where $A_n$ is the number of $s$ with $1 \le s < n$ and $\hat p_{i,s} > \eta$, and

$$B_n = \sum_{s=1}^{n-1} \mathbf{1}\{\hat p_{a,s} < \theta\} \, e^{s \, d(\hat p_{a,s}, \theta)}.$$

The values $d(\eta, \theta)$ and $d(\hat p_{a,s}, \theta)$ are finite, as $0 < \theta < 1$. The
bound holds for every pair of arms and all stacks; it is used with $a$ an arm of largest mean.

For rewards in $\{0, 1\}$, $\hat p_{j,s}$ is the source's empirical mean $\hat\mu_{j,s}$ of the
first $s$ rewards of arm $j$, and $N_i(n)$ is its number $N_n(i)$ of plays of arm $i$ up to time
$n$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
Section 6, Lemma 7 (p. 371) and its proof (p. 372): each play of a suboptimal arm at which the
upper confidence bound of the optimal arm is at least its mean is charged to the number of
earlier plays of the suboptimal arm, at most once for each number. The source does not state
this bound, which compares the indices with a level $\theta$ below the optimal mean and is
derived here. <https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem pullCount_klRun_le [NeZero k] (x : ℕ → Fin k → ℝ) (a i : Fin k) {η θ : I}
    (hηθ : η < θ) (hθ1 : θ < 1) (n : ℕ) :
    (pullCount i (klRun x n) : ℝ) ≤ max k 2 +
      max (budget n) 0 / (binaryRelativeEntropy η θ).toReal +
      #{s ∈ Ico 1 n | η < stackRate i s x} +
      ∑ s ∈ Ico 1 n, if stackRate a s x < θ then
        Real.exp (s * (binaryRelativeEntropy (stackRate a s x) θ).toReal) else 0 :=
  pullCount_detRun_le_of_index (fun _ h ↦ klArm h) x a i hηθ hθ1 klIndex
    (fun _ _ _ _ h ↦ le_klIndex_of h)
    (fun _ _ s b hrq h ↦
      (le_sSup_mul_binaryRelativeEntropy_le_iff (ENNReal.natCast_ne_top s) hrq).1 h)
    (fun r hr ↦ binaryRelativeEntropy_antitoneOn_left θ (Set.mem_Iic.2 (hr.trans hηθ.le))
      (Set.mem_Iic.2 hηθ.le) hr)
    (fun _ ht j ↦ one_le_pullCount_klRun x j ht)
    (fun t ht j ↦ by
      have h := klIndex_le_klArm_of_le (detRun (fun _ h ↦ klArm h) x t) ht j
      rw [historyRate_detRun, historyRate_detRun] at h
      exact h)
    n

/- A function of the number of entries equal to `1` among the first `s` entries of a stack is
integrable for every finite measure on the stacks. -/
private theorem integrable_comp_stackHits (μ : Measure (ℕ → Fin k → ℝ)) [IsFiniteMeasure μ]
    (j : Fin k) (s : ℕ) (φ : ℕ → ℝ) : Integrable (fun x ↦ φ (stackHits j s x)) μ := by
  refine Integrable.of_bound
    ((measurable_of_countable φ).comp (measurable_stackHits j s)).aestronglyMeasurable
    (∑ m ∈ range (s + 1), ‖φ m‖) (ae_of_all _ fun x ↦ ?_)
  exact single_le_sum (f := fun m ↦ ‖φ m‖) (fun _ _ ↦ norm_nonneg _)
    (mem_range.2 (Nat.lt_succ_of_le (stackHits_le j s x)))

/- The term of the optimal arm's count `s` in the bound is integrable for every finite measure on
the stacks. -/
private theorem integrable_exp_stackRate (μ : Measure (ℕ → Fin k → ℝ)) [IsFiniteMeasure μ]
    (a : Fin k) (θ : I) (s : ℕ) :
    Integrable (fun x ↦ if stackRate a s x ≤ θ then
      Real.exp (s * (binaryRelativeEntropy (stackRate a s x) θ).toReal) else 0) μ :=
  integrable_comp_stackHits μ a s fun m ↦ if ofCounts m s ≤ θ then
    Real.exp (s * (binaryRelativeEntropy (ofCounts m s) θ).toReal) else 0

private theorem measurableSet_lt_stackRate (i : Fin k) (η : I) (s : ℕ) :
    MeasurableSet {x : ℕ → Fin k → ℝ | η < stackRate i s x} :=
  measurable_stackHits i s (MeasurableSet.of_discrete (s := {m : ℕ | η < ofCounts m s}))

/-- **Expected number of plays of an arm by KL-UCB.** Let $k \ge 1$, let
$\nu = (P_0, \dots, P_{k-1})$ be a stochastic $k$-armed bandit (`Bandit.StochasticBandit`), and let
$N_i(n)$ be the number of plays of arm $i$ in the first $n$ rounds of KL-UCB (`klucb`) under the
canonical bandit model (`Bandit.canonicalLaw`). Let the reward stacks $x = (x_{m,j})$ be
independent, with $x_{m,j}$ of law $P_j$ (`UCB.stackLaw`), and for $s \ge 1$ let $\hat p_{j,s}$ be
the fraction of the first $s$ entries of the stack of arm $j$ that equal $1$ (`stackRate`). Let
$d$ be the relative entropy of Bernoulli laws in nats
(`MathlibExt.InformationTheory.binaryRelativeEntropy`) and let $f(n) = \log n + 3 \log \log n$
(`budget`). For all arms $a, i$ and all $\eta < \theta < 1$ in $[0, 1]$,

$$\mathbb{E}[N_i(n)] \le \max(k, 2) + \frac{\max(f(n), 0)}{d(\eta, \theta)} + A_n + B_n,$$

where

$$A_n = \sum_{s=1}^{n} \mathbb{P}(\hat p_{i,s} > \eta)$$

and $B_n = \sum_{s=1}^{n} \mathbb{E}[Z_s]$, with

$$Z_s = \mathbf{1}\{\hat p_{a,s} \le \theta\} \, e^{s \, d(\hat p_{a,s}, \theta)}.$$

The values $d(\eta, \theta)$ and $d(\hat p_{a,s}, \theta)$ are finite, as $0 < \theta < 1$. No
assumption is made on the reward laws; the bound is used for Bernoulli rewards, with $a$ an arm
of largest mean $\mu_a$ and $\mu_i < \eta < \theta < \mu_a$.

For rewards in $\{0, 1\}$, $\hat p_{j,s}$ is the source's empirical mean $\hat\mu_{j,s}$ of the
first $s$ rewards of arm $j$, and $N_i(n)$ is its number $N_n(i)$ of plays of arm $i$ up to time
$n$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
Section 6, the proof of Theorem 2 (pp. 370–372). For rewards in $[0, 1]$ that proof bounds the
expected number of plays of a suboptimal arm by the probabilities that the upper confidence bound
of the optimal arm is below the optimal mean $\mu^*$, plus the expected number of $s \le n$ with
$s \, d^+(\hat\mu_s, \mu^*) < \log n + 3 \log \log n$. Here $\hat\mu_s$ is the mean of the first $s$
rewards of the suboptimal arm and $d^+(x, y) = d(x, y)$ for $x < y$, $0$ otherwise. The source
calls the suboptimal arm $a$ and the optimal mean $\mu_1$. It does not state the bound above, which
uses two levels $\eta < \theta$ and is derived here.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem integral_pullCount_klucb_le [NeZero k] (ν : StochasticBandit k)
    (a i : Fin k) {η θ : I} (hηθ : η < θ) (hθ1 : θ < 1) (n : ℕ) :
    ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν klucb n ≤
      max k 2 + max (budget n) 0 / (binaryRelativeEntropy η θ).toReal +
      ∑ s ∈ Icc 1 n, (UCB.stackLaw ν).real {x | η < stackRate i s x} +
      ∑ s ∈ Icc 1 n, ∫ x, (if stackRate a s x ≤ θ then
        Real.exp (s * (binaryRelativeEntropy (stackRate a s x) θ).toReal) else 0)
          ∂UCB.stackLaw ν := by
  set C : ℝ := max k 2 + max (budget n) 0 / (binaryRelativeEntropy η θ).toReal with hC
  set G : ℕ → (ℕ → Fin k → ℝ) → ℝ := fun s x ↦ if stackRate a s x ≤ θ then
    Real.exp (s * (binaryRelativeEntropy (stackRate a s x) θ).toReal) else 0 with hG
  set A : ℕ → Set (ℕ → Fin k → ℝ) := fun s ↦ {x | η < stackRate i s x} with hA
  have hAm : ∀ s, MeasurableSet (A s) := fun s ↦ measurableSet_lt_stackRate i η s
  have hGnn : ∀ s x, 0 ≤ G s x := fun s x ↦ by
    simp only [hG]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hcount : Measurable fun h : History k n ↦ (pullCount i h : ℝ) :=
    (measurable_of_countable fun m : ℕ ↦ (m : ℝ)).comp (measurable_pullCount i)
  rw [integral_canonicalLaw_eq_integral_detRun ν klucb (f := fun _ h ↦ klArm h)
    (fun t ↦ measurable_klArm t) (fun t ↦ klucb_kernel t) n hcount]
  -- The pathwise bound, with the sums over `Icc 1 n`.
  have hle : ∀ x : ℕ → Fin k → ℝ, (pullCount i (detRun (fun _ h ↦ klArm h) x n) : ℝ) ≤
      C + ∑ s ∈ Icc 1 n, (A s).indicator 1 x + ∑ s ∈ Icc 1 n, G s x := by
    intro x
    have h := pullCount_klRun_le x a i hηθ hθ1 n
    have h1 : (#{s ∈ Ico 1 n | η < stackRate i s x} : ℝ) ≤ ∑ s ∈ Icc 1 n, (A s).indicator 1 x := by
      rw [natCast_card_filter]
      refine (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self fun s _ _ ↦ by
        split_ifs <;> norm_num).trans_eq (sum_congr rfl fun s _ ↦ ?_)
      simp only [hA, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    have h2 : (∑ s ∈ Ico 1 n, if stackRate a s x < θ then
        Real.exp (s * (binaryRelativeEntropy (stackRate a s x) θ).toReal) else 0) ≤
        ∑ s ∈ Icc 1 n, G s x := by
      refine (sum_le_sum fun s _ ↦ ?_).trans
        (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self fun s _ _ ↦ hGnn s x)
      simp only [hG]
      split_ifs with h3 h4
      · exact le_rfl
      · exact absurd h3.le h4
      · exact (Real.exp_pos _).le
      · exact le_rfl
    have : (pullCount i (klRun x n) : ℝ) = pullCount i (detRun (fun _ h ↦ klArm h) x n) := rfl
    rw [← this]
    calc (pullCount i (klRun x n) : ℝ) ≤ C + #{s ∈ Ico 1 n | η < stackRate i s x} +
          ∑ s ∈ Ico 1 n, if stackRate a s x < θ then
            Real.exp (s * (binaryRelativeEntropy (stackRate a s x) θ).toReal) else 0 := h
      _ ≤ _ := add_le_add (add_le_add le_rfl h1) h2
  -- Integrability.
  have hintL : Integrable (fun x : ℕ → Fin k → ℝ ↦
      (pullCount i (detRun (fun _ h ↦ klArm h) x n) : ℝ)) (UCB.stackLaw ν) := by
    refine Integrable.of_bound
      (hcount.comp (measurable_detRun (fun t ↦ measurable_klArm t) n)).aestronglyMeasurable
      n (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_natCast]
    exact_mod_cast pullCount_le i _
  have hI : ∀ s, Integrable ((A s).indicator (1 : (ℕ → Fin k → ℝ) → ℝ)) (UCB.stackLaw ν) :=
    fun s ↦ (integrable_const 1).indicator (hAm s)
  have hGi : ∀ s, Integrable (G s) (UCB.stackLaw ν) :=
    fun s ↦ integrable_exp_stackRate (UCB.stackLaw ν) a θ s
  have hS1 : Integrable (fun x ↦ ∑ s ∈ Icc 1 n, (A s).indicator 1 x) (UCB.stackLaw ν) :=
    integrable_finsetSum _ fun s _ ↦ hI s
  have hS2 : Integrable (fun x ↦ ∑ s ∈ Icc 1 n, G s x) (UCB.stackLaw ν) :=
    integrable_finsetSum _ fun s _ ↦ hGi s
  have hCS1 : Integrable (fun x ↦ C + ∑ s ∈ Icc 1 n, (A s).indicator 1 x) (UCB.stackLaw ν) :=
    (integrable_const C).add hS1
  have hintR : Integrable (fun x ↦ C + ∑ s ∈ Icc 1 n, (A s).indicator 1 x +
      ∑ s ∈ Icc 1 n, G s x) (UCB.stackLaw ν) :=
    hCS1.add hS2
  have hind : ∀ s, ∫ x, (A s).indicator 1 x ∂UCB.stackLaw ν = (UCB.stackLaw ν).real (A s) :=
    fun s ↦ integral_indicator_one (hAm s)
  refine (integral_mono hintL hintR hle).trans_eq ?_
  rw [integral_add hCS1 hS2, integral_add (integrable_const C) hS1,
    integral_finsetSum _ fun s _ ↦ hI s, integral_finsetSum _ fun s _ ↦ hGi s]
  simp only [integral_const, probReal_univ, one_smul, hind]
  rw [hA, hG]

end KLUCB

end Cslib.MachineLearning.KLUCB
