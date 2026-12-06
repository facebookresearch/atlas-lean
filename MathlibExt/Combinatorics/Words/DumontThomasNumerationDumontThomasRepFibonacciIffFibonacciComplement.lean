/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.DumontThomasNumeration
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Combinatorics.Words.DumontThomasRepresentationRange


/-!
# Fibonacci complement numeration

For a two-sided period-two Fibonacci substitution point with seed `1|0`, characterizes
Dumont–Thomas representations by their digits and integer value.

## References

* Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
  ℤ*, INTEGERS 24 (2024), Article A112, Proposition 9.2.
-/

namespace MetaMathlibExt

@[expose] public section

private abbrev fibImage (a : Fin 2) : List (Fin 2) := if a = 0 then [0, 1] else [0]

private theorem fib_lengths (k : ℕ) :
    (morphIterate fibImage k [0]).length = Nat.fib (k + 2) ∧
      (morphIterate fibImage k [1]).length = Nat.fib (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    constructor
    · rw [morphIterate_succ_right, morphExtend_singleton]
      change (morphIterate fibImage k ([0] ++ [1])).length = _
      rw [morphIterate_append, List.length_append, ih.1, ih.2]
      rw [Nat.add_comm (Nat.fib (k + 2)) (Nat.fib (k + 1))]
      simpa only [Nat.add_assoc] using (Nat.fib_add_two (n := k + 1)).symm
    · rw [morphIterate_succ_right, morphExtend_singleton]
      exact ih.1

private theorem fib_growing (a : Fin 2) :
    Filter.Tendsto (fun k => (morphIterate fibImage k [a]).length)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b + 5, fun k hk => ?_⟩
  have hbound := Nat.le_fib_self (n := k + 1) (by omega)
  fin_cases a
  · change b ≤ (morphIterate fibImage k [0]).length
    rw [(fib_lengths k).1]
    have hmono : Nat.fib (k + 1) ≤ Nat.fib (k + 2) :=
      Nat.fib_le_fib_succ
    omega
  · change b ≤ (morphIterate fibImage k [1]).length
    rw [(fib_lengths k).2]
    omega

private theorem fib_periodic (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint fibImage γ 2) (hγneg : γ (-1) = 1)
    (hγ₀ : γ 0 = 0) : IsPeriodicPointWithGrowingSeed fibImage γ 2 := by
  apply IsPeriodicPointWithGrowingSeed.of_least_period
  · apply IsSubstitution.of_nonempty_images (a := 0)
    · intro a
      fin_cases a <;> decide
    · exact fib_growing 0
  · exact hγ
  · intro q hq
    by_contra h
    have hqone : q = 1 := by have := hq.one_le; omega
    subst q
    have he := hq.2.2 1 0
    simp [List.range_succ, morphIterate_succ_right, morphIterate_zero,
      morphExtend_singleton, hγneg, fibImage] at he
  · simpa only [hγ₀] using fib_growing 0
  · simpa only [hγneg] using fib_growing 1

private theorem fib_run (a : Fin 2) (w : List ℕ) :
    (substitutionAutomaton fibImage a w).isSome ↔
      (∀ d ∈ w, d < 2) ∧ ¬ [1, 1] <:+: w ∧ (a = 1 → ¬ [1] <+: w) := by
  induction w generalizing a with
  | nil => simp [substitutionAutomaton_nil]
  | cons d w ih =>
    fin_cases a <;> rcases d with _ | _ | d <;>
      simp [substitutionAutomaton_cons, fibImage, ih, List.infix_cons_iff,
        List.cons_prefix_cons, not_or, and_assoc, and_comm]

private theorem fib_seed (w : List ℕ) :
    (seedAutomaton fibImage 1 0 w).isSome ↔
      w ≠ [] ∧ (∀ d ∈ w, d < 2) ∧ ¬ [1, 1] <:+: w := by
  cases w with
  | nil => simp [seedAutomaton_nil]
  | cons d w =>
    rcases d with _ | _ | d <;>
      simp [seedAutomaton, fib_run, List.infix_cons_iff, List.cons_prefix_cons,
        not_or, and_assoc, and_comm]

private theorem fib_language (γ : ℤ → Fin 2) (hγneg : γ (-1) = 1)
    (hγ₀ : γ 0 = 0) (w : List ℕ) :
    w ∈ dumontThomasLanguage fibImage γ 2 ↔
      w.length % 2 = 1 ∧ (∀ d ∈ w, d < 2) ∧ ¬ [1, 1] <:+: w ∧
        ¬ [0, 0, 0] <+: w ∧ ¬ [1, 0, 1] <+: w := by
  have hlen : (∃ ℓ : ℕ, w.length = ℓ * 2 + 1) ↔ w.length % 2 = 1 := by
    constructor
    · rintro ⟨ℓ, hℓ⟩
      omega
    · intro h
      exact ⟨w.length / 2, by omega⟩
  have hne : w.length % 2 = 1 → w ≠ [] := by
    intro h he
    simp [he] at h
  simp only [mem_dumontThomasLanguage, hγneg, hγ₀, lastLetterDigits_fibonacci,
    hlen, fib_seed]
  change (_ ∧ (w ≠ [] ∧ _ ∧ _) ∧ _ ∧ _) ↔ _
  tauto

private theorem fib_value_digits (b k : ℕ) (f : ℕ → ℕ) :
    fibonacciComplementValue (b :: (List.range k).reverse.map f) =
      (∑ i ∈ Finset.range k, (f i : ℤ) * (Nat.fib (i + 2) : ℤ)) -
        (b : ℤ) * (Nat.fib (k + 1) : ℤ) := by
  simp only [fibonacciComplementValue, List.length_cons, List.length_map,
    List.length_reverse, List.length_range, List.headD_cons, List.reverse_cons,
    ← List.map_reverse, List.reverse_reverse, Finset.sum_range_succ]
  have hlast : (((List.range k).map f ++ [b]).getD k 0) = b := by
    rw [List.getD_append_right]
    · simp
    · simp
  rw [hlast]
  have hsum : (∑ i ∈ Finset.range k,
      ((((List.range k).map f ++ [b]).getD i 0 : ℕ) : ℤ) * (Nat.fib (i + 2) : ℤ)) =
      ∑ i ∈ Finset.range k, (f i : ℤ) * (Nat.fib (i + 2) : ℤ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < ((List.range k).map f).length := by simpa using hi
    rw [List.getD_append _ _ _ _ hi', List.getD_eq_getElem _ _ hi']
    simp
  rw [hsum, Nat.fib_add_two (n := k + 1), Nat.cast_add]
  ring

private theorem fib_prefix_weight (a : Fin 2) (m : List (Fin 2)) (c : Fin 2)
    (h : m ++ [c] <+: fibImage a) (i : ℕ) :
    (morphIterate fibImage i m).length = m.length * Nat.fib (i + 2) := by
  have hlen : m.length < 2 := by
    have ha : (fibImage a).length ≤ 2 := by fin_cases a <;> decide
    have hb := h.length_le
    simp only [List.length_append, List.length_singleton] at hb
    omega
  cases m with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    induction i with
    | zero => rfl
    | succ i ih =>
      have hn : morphIterate fibImage i [] = [] := List.length_eq_zero_iff.mp ih
      rw [morphIterate_succ, hn, morphExtend_nil]
      rfl
  | cons d m =>
    have hm : m = [] := by apply List.length_eq_zero_iff.mp; simp at hlen; omega
    subst m
    have hd : d = 0 := by
      unfold fibImage at h
      split at h <;>
        simp only [List.cons_append, List.nil_append, List.cons_prefix_cons] at h <;>
        exact h.1
    subst d
    simpa using (fib_lengths i).1

private theorem fib_expansion_weight (a : Fin 2) (k : ℕ)
    (s : ℕ → List (Fin 2) × Fin 2) (hs : IsLetterAdmissibleSequence fibImage a s (k - 1)) :
    (((List.range k).reverse.map fun i => morphIterate fibImage i (s i).1).flatten).length =
      ∑ i ∈ Finset.range k, (s i).1.length * Nat.fib (i + 2) := by
  rw [List.length_flatten, List.map_map, List.map_reverse, List.sum_reverse]
  have hsum := List.sum_toFinset
    (fun i => (morphIterate fibImage i (s i).1).length) (List.nodup_range (n := k))
  change ((List.range k).map fun i => (morphIterate fibImage i (s i).1).length).sum = _
  rw [← hsum]
  rw [List.toFinset_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < k := Finset.mem_range.mp hi
  by_cases htop : i = k - 1
  · subst i
    exact fib_prefix_weight a (s (k - 1)).1 (s (k - 1)).2 hs.2 (k - 1)
  · have hlt : i < k - 1 := by omega
    exact fib_prefix_weight (s (i + 1)).2 (s i).1 (s i).2 (hs.1 i hlt) i

private theorem fib_rep_value (γ : ℤ → Fin 2) (hγneg : γ (-1) = 1)
    (hγ₀ : γ 0 = 0) (n : ℤ) (w : List ℕ)
    (h : IsDumontThomasRep fibImage γ 2 n w) : fibonacciComplementValue w = n := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hpos | hneg
  · decide
  · exact fibonacciComplementValue_examples.1
  · obtain ⟨N, k, s, hN, rfl, hk, hs, htop, hpre, rfl⟩ := hpos
    rw [hγ₀] at hs
    have hw := fib_expansion_weight 0 k s hs
    have hlength := congrArg List.length hpre
    simp only [List.length_map, List.length_range] at hlength
    rw [fib_value_digits]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    simp only [← Nat.cast_mul]
    rw [← Nat.cast_sum]
    rw [← hw, ← hlength]
  · obtain ⟨N, k, s, hN, rfl, hk, hNk, hs, htop, hpre, rfl⟩ := hneg
    rw [hγneg] at hs hNk hpre
    have hw := fib_expansion_weight 1 k s hs
    have hlength := congrArg List.length hpre
    simp only [List.length_map, List.length_range, (fib_lengths k).2] at hlength
    rw [(fib_lengths k).2] at hNk
    rw [fib_value_digits]
    simp only [Nat.cast_one, one_mul]
    have hsum : (∑ i ∈ Finset.range k,
        ((s i).1.length : ℤ) * (Nat.fib (i + 2) : ℤ)) =
        (Nat.fib (k + 1) - N : ℕ) := by
      simp only [← Nat.cast_mul]
      rw [← Nat.cast_sum]
      rw [← hw, ← hlength]
    rw [hsum, Nat.cast_sub hNk]
    omega

/-- **Fibonacci complement numeration.** Let $\varphi$ be the Fibonacci substitution on
$\{0, 1\}$, given by $\varphi(0) = 01$ and $\varphi(1) = 0$, and let
$\gamma : \mathbb{Z} \to \{0, 1\}$ be a two-sided periodic point of $\varphi$ with period $2$
such that $\gamma_{-1} = 1$ and $\gamma_0 = 0$. Then for every integer $n$ and every finite
word $w$ over $\mathbb{N}$, $w$ is the Dumont–Thomas complement representation of $n$ for
$\varphi$, $\gamma$ and period $2$ if and only if $w$ has odd length, every digit of $w$ is
$0$ or $1$, the word $11$ does not occur in $w$, $w$ starts neither with $000$ nor with $101$,
and the Fibonacci complement value of $w$ is $n$.

Period $2$ is automatically the least period here, since $\varphi(1) = 0$ does not end in $1$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Proposition 9.2. -/
public theorem dumontThomasRep_fibonacci_iff_fibonacciComplement (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2)
    (hγneg : γ (-1) = 1) (hγ₀ : γ 0 = 0) (n : ℤ) (w : List ℕ) :
    IsDumontThomasRep (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2 n w ↔
      (w.length % 2 = 1 ∧ (∀ d ∈ w, d < 2) ∧ ¬ [1, 1] <:+: w ∧ ¬ [0, 0, 0] <+: w ∧
        ¬ [1, 0, 1] <+: w ∧ fibonacciComplementValue w = n)
    := by
  have hper := fib_periodic γ hγ hγneg hγ₀
  have hrange := range_dumontThomasRep fibImage γ 2 hper w
  have hlanguage := fib_language γ hγneg hγ₀ w
  constructor
  · intro h
    obtain ⟨hodd, hbinary, hinfix, hzero, hone⟩ := hlanguage.mp (hrange.mp ⟨n, h⟩)
    exact ⟨hodd, hbinary, hinfix, hzero, hone, fib_rep_value γ hγneg hγ₀ n w h⟩
  · rintro ⟨hodd, hbinary, hinfix, hzero, hone, hvalue⟩
    obtain ⟨m, hm⟩ := hrange.mpr (hlanguage.mpr ⟨hodd, hbinary, hinfix, hzero, hone⟩)
    have he := fib_rep_value γ hγneg hγ₀ m w hm
    have hmn : m = n := he.symm.trans hvalue
    simpa only [hmn] using hm

end

end MetaMathlibExt
