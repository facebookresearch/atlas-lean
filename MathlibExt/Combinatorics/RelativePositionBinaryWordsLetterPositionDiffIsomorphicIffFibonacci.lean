/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import Mathlib.Logic.Equiv.Bool
import MathlibExt.Combinatorics.Words.RelativePositionInjective
import MathlibExt.Combinatorics.Words.FibonacciDeletion

/-!
# Injective gap codings of binary words

In a binary word in which both letters occur infinitely often, both letter-position gap
sequences are injective codings of the word exactly when it is the Fibonacci word or its
reflection. The proof determines the coding values and uses uniqueness from relative positions.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 49
(`jis-2025-25.1.5-cor-49`).
-/

namespace MetaMathlibExt



private theorem head_next {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = true) (σ : Bool → ℕ)
    (hσ : ∀ n, 1 ≤ n → letterPosition w true (n + 1) -
      letterPosition w true n = σ (w (n - 1))) : w 1 = false := by
  let k := letterPosition w false 1
  have hk : w k = false := Nat.nth_mem_of_infinite hw.2 0
  have hkpos : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this, h₀] at hk
  have before (i : ℕ) (hi : i < k) : w i = true := by
    cases h : w i with
    | true => rfl
    | false =>
      have hle := Nat.nth_monotone hw.2 (Nat.zero_le (Nat.count (fun j => w j = false) i))
      rw [Nat.nth_count h] at hle
      change k ≤ i at hle
      omega
  have count (i : ℕ) (hi : i ≤ k) : Nat.count (fun j => w j = true) i = i := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.count_succ, ih (by omega), before i (by omega)]; simp
  have position (i : ℕ) (hi : i < k) : letterPosition w true (i + 1) = i := by
    simpa only [letterPosition, Nat.add_sub_cancel, count i hi.le] using
      Nat.nth_count (p := fun j => w j = true) (before i hi)
  have hkone : k = 1 := by
    by_contra h
    have hklarge : 1 < k := by omega
    have hfirst := hσ 1 le_rfl
    rw [position 1 hklarge, position 0 hkpos] at hfirst
    simp only [Nat.sub_self, h₀] at hfirst
    have hlast := hσ k (by omega)
    have hp : letterPosition w true k = k - 1 := by
      simpa only [Nat.sub_add_cancel hkpos] using position (k - 1) (by omega)
    rw [before (k - 1) (by omega), hp] at hlast
    have hnext := Nat.nth_strictMono hw.1 (by omega : k - 1 < k)
    have hletter := Nat.nth_mem_of_infinite hw.1 k
    simp only [letterPosition, Nat.add_sub_cancel] at hlast
    have heq : Nat.nth (fun j => w j = true) k = k := by omega
    rw [heq, hk] at hletter
    contradiction
  rwa [hkone] at hk

private theorem coding_values {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = true) (σa σb : Bool → ℕ) (ha : Function.Injective σa)
    (hb : Function.Injective σb)
    (hσ : ∀ n, 1 ≤ n →
      letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
        letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) :
    σa true = 2 ∧ σa false = 1 ∧ σb true = 3 ∧ σb false = 2 := by
  have h₁ := head_next hw h₀ σa (fun n hn => (hσ n hn).1)
  let pa := Nat.nth (fun i => w i = true)
  let pb := Nat.nth (fun i => w i = false)
  have step (n : ℕ) : pa (n + 1) = pa n + σa (w n) ∧
      pb (n + 1) = pb n + σb (w n) := by
    have h := hσ (n + 1) (by omega)
    have hpa := Nat.nth_strictMono hw.1 (Nat.lt_succ_self n)
    have hpb := Nat.nth_strictMono hw.2 (Nat.lt_succ_self n)
    simp only [letterPosition, Nat.add_sub_cancel] at h
    simp only [Nat.succ_eq_add_one] at hpa hpb
    dsimp [pa, pb]
    omega
  have position (i : ℕ) :
      (if w i then pa (Nat.count (fun j => w j = true) i)
        else pb (Nat.count (fun j => w j = false) i)) = i := by
    cases hi : w i
    · exact Nat.nth_count hi
    · exact Nat.nth_count hi
  have different (i j : ℕ) : pa i ≠ pb j := by
    intro h
    have hpa := Nat.nth_mem_of_infinite hw.1 i
    have hpb := Nat.nth_mem_of_infinite hw.2 j
    change w (pa i) = true at hpa
    change w (pb j) = false at hpb
    rw [h, hpb] at hpa
    contradiction
  have ha' : σa true ≠ σa false := fun h => Bool.noConfusion (ha h)
  have hb' : σb true ≠ σb false := fun h => Bool.noConfusion (hb h)
  have ba := Nat.le_nth_count hw.1 7
  have bb := Nat.le_nth_count hw.2 7
  have p0 := position 0
  have s0 := step 0
  have p1 := position 1
  have s1 := step 1
  have p2 := position 2
  have s2 := step 2
  have p3 := position 3
  have s3 := step 3
  have p4 := position 4
  have s4 := step 4
  have p5 := position 5
  have s5 := step 5
  have p6 := position 6
  have s6 := step 6
  have d34 := different 3 4
  have d54 := different 5 4
  cases h2 : w 2 <;>
  cases h3 : w 3 <;>
  cases h4 : w 4 <;>
  cases h5 : w 5 <;>
  cases h6 : w 6 <;>
    simp only [Nat.count_succ, Nat.count_zero, h₀, h₁, h2, h3, h4, h5, h6,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Nat.reduceAdd] at p0 p1 p2 p3 p4 p5 p6 ba bb <;>
    simp only [h₀, h₁, h2, h3, h4, h5, h6, Nat.reduceAdd] at s0 s1 s2 s3 s4 s5 s6 <;>
    change 7 ≤ pa _ at ba <;>
    change 7 ≤ pb _ at bb <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem fibonacci_both : BothLettersInfinite (fun i => !fibInf i) := by
  have inf (b : Bool) : {i | (!fibInf i) = b}.Infinite := by
    by_contra h
    have hf : {i | (!fibInf i) = b}.Finite := Set.not_infinite.mp h
    let n := hf.toFinset.card + 1
    have hp : letterPosition (fun i => !fibInf i) b n = 0 :=
      Nat.nth_of_card_le hf (by dsimp [n]; omega)
    have hp' : letterPosition (fun i => !fibInf i) b (n + 1) = 0 :=
      Nat.nth_of_card_le hf (by dsimp [n]; omega)
    obtain ⟨ha, hb, _⟩ := fibonacciWord_letterPosition_diff
    have hn : 1 ≤ n := by dsimp [n]; omega
    cases b
    · have hg := hb n hn
      rw [hp, hp'] at hg
      split_ifs at hg
    · have hg := ha n hn
      rw [hp, hp'] at hg
      split_ifs at hg
  exact ⟨inf true, inf false⟩

private theorem eq_fibonacci_of_codings {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = true) (σa σb : Bool → ℕ) (ha : Function.Injective σa)
    (hb : Function.Injective σb)
    (hσ : ∀ n, 1 ≤ n →
      letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
        letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) :
    w = (fun i => !fibInf i) := by
  obtain ⟨haa, hab, hba, hbb⟩ := coding_values hw h₀ σa σb ha hb hσ
  have h₁ := head_next hw h₀ σa (fun n hn => (hσ n hn).1)
  have hr (n : ℕ) : relativePosition w (n + 1) = n + 1 := by
    induction n with
    | zero => exact relativePosition_one_of_head_ab h₀ h₁
    | succ n ih =>
      have h := hσ (n + 1) (by omega)
      have hpa := Nat.nth_strictMono hw.1 (Nat.lt_succ_self n)
      have hpb := Nat.nth_strictMono hw.2 (Nat.lt_succ_self n)
      simp only [Nat.succ_eq_add_one] at hpa hpb
      simp only [relativePosition, letterPosition, Nat.add_sub_cancel] at ih ⊢ h
      cases hc : w n <;> simp only [hc, haa, hab, hba, hbb] at h <;> omega
  apply (eq_iff_relativePosition_eq hw fibonacci_both).2
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [hr, fibonacciWord_letterPosition_diff.2.2 _ hn]
  omega

private theorem reflect_position (w : ℕ → Bool) (b : Bool) (n : ℕ) :
    letterPosition (fun i => !w i) b n = letterPosition w (!b) n := by
  cases b <;> simp [letterPosition]

/-- **The Fibonacci word and its reflection are the words isomorphic to their gap sequences.**
Let $w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite binary word over the letters $a$ and $b$ in
which both letters occur infinitely often. For a letter $\alpha$ let $p_\alpha(n)$ be
the position (counting from $0$) of the $n$-th occurrence of $\alpha$ in $w$ and
$\Delta p_\alpha(n) = p_\alpha(n+1) - p_\alpha(n)$. Call $\Delta p_a$ and $\Delta p_b$ codings of
$w$ if there are maps $\sigma_a, \sigma_b$ from $\{a, b\}$ to the natural numbers with
$\Delta p_a(n) = \sigma_a(\ell_{n-1})$ and $\Delta p_b(n) = \sigma_b(\ell_{n-1})$ for all
$n \ge 1$, and injective codings if moreover $\sigma_a$ and $\sigma_b$ are injective. Let
$f = abaab\cdots$ be the infinite Fibonacci word written with $a$ for $0$ and $b$ for $1$, and
$\bar f$ the word $f$ with $a$ and $b$ exchanged. Then $\Delta p_a$ and $\Delta p_b$ are injective
codings of $w$ if and only if $w = f$ or $w = \bar f$.

The paper's word "aperiodic" is dropped, as in Theorem 46 and Corollary 48.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 49
(`jis-2025-25.1.5-cor-49`). -/
public theorem letterPosition_diff_isomorphic_iff_fibonacci {w : ℕ → Bool}
    (hw : BothLettersInfinite w) :
    (∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
        ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) ↔
      w = (fun i => !fibInf i) ∨ w = fibInf
    := by
  constructor
  · rintro ⟨σa, σb, ha, hb, hσ⟩
    cases h₀ : w 0 with
    | true => exact Or.inl (eq_fibonacci_of_codings hw h₀ σa σb ha hb hσ)
    | false =>
      have hv : BothLettersInfinite (fun i => !w i) := by
        simpa [BothLettersInfinite] using And.intro hw.2 hw.1
      have h := eq_fibonacci_of_codings hv (by simp [h₀])
        (fun b => σb (!b)) (fun b => σa (!b))
        (hb.comp Bool.not_injective) (ha.comp Bool.not_injective) (fun n hn => by
          simpa only [reflect_position, Bool.not_false, Bool.not_true, Bool.not_not] using
            And.intro (hσ n hn).2 (hσ n hn).1)
      exact Or.inr (funext fun i => by simpa using congrArg Bool.not (congrFun h i))
  · rintro (rfl | rfl)
    · refine ⟨(fun b => if b then 2 else 1), (fun b => if b then 3 else 2),
        by decide, by decide, fun n hn => ?_⟩
      exact ⟨fibonacciWord_letterPosition_diff.1 n hn,
        fibonacciWord_letterPosition_diff.2.1 n hn⟩
    · refine ⟨(fun b => if b then 2 else 3), (fun b => if b then 1 else 2),
        by decide, by decide, fun n hn => ?_⟩
      have ha := fibonacciWord_letterPosition_diff.1 n hn
      have hb := fibonacciWord_letterPosition_diff.2.1 n hn
      rw [reflect_position, reflect_position] at ha hb
      cases hc : fibInf (n - 1) <;> simpa [hc] using And.intro hb ha

end MetaMathlibExt
