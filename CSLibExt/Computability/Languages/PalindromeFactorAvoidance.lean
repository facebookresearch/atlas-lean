/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Finite
public import Mathlib.Data.List.Palindrome

/-!
# Detecting palindromes by short contiguous factors

Peeling matching letters off a palindrome changes its length by two. A length cutoff
therefore needs two window sizes, or just one when the parity is prescribed.
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

/-- **Palindromic factor avoidance at selected lengths.** A word belongs when none of its
contiguous palindromes has length in `S`. The empty list counts as a factor of every word.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 4(u,w), p. 23,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The questions ask to classify two binary avoidance languages: lengths at least three and positive
even lengths. Avoidance for a set of lengths and an arbitrary alphabet is defined here. -/
def avoidPalindromicFactors (S : Set ℕ) : Language α :=
  {w | ∀ p : List α, p <:+: w → p.Palindrome → p.length ∉ S}

private theorem palindrome_infix_at_length {p : List α} (hp : p.Palindrome) {n : ℕ}
    (hle : n ≤ p.length) (hmod : n % 2 = p.length % 2) :
    ∃ q : List α, q <:+: p ∧ q.Palindrome ∧ q.length = n := by
  induction hp with
  | nil => exact ⟨[], List.infix_rfl, .nil, Nat.le_zero.mp hle |>.symm⟩
  | singleton a =>
    refine ⟨[a], List.infix_rfl, .singleton _, ?_⟩
    change n ≤ 1 at hle
    change n % 2 = 1 at hmod
    change 1 = n
    omega
  | @cons_concat a p hp ih =>
    have hlen : (a :: (p ++ [a])).length = p.length + 2 := by simp
    rw [hlen] at hle hmod
    by_cases heq : n = p.length + 2
    · exact ⟨_, List.infix_rfl, .cons_concat _ hp, hlen.trans heq.symm⟩
    · obtain ⟨q, hqp, hq, hn⟩ := ih (by omega) (by omega)
      exact ⟨q, hqp.trans (List.infix_append [a] p [a]), hq, hn⟩

/-- **One window size for a fixed parity.** On any alphabet, forbidding palindromes of
length `k` already excludes those of lengths `k + 2, k + 4, …` as contiguous factors.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 4(w), p. 23,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks to classify avoidance of positive even binary palindromic factors. The exact
single-window criterion for either parity and arbitrary starting length is proved here. -/
theorem avoidPalindromicFactors_parity (k : ℕ) :
    avoidPalindromicFactors {n | k ≤ n ∧ n % 2 = k % 2} =
      (avoidPalindromicFactors {k} : Language α) := by
  ext w
  constructor
  · intro h p hi hp hk
    exact h p hi hp (by change p.length = k at hk; simp [hk])
  · intro h p hi hp ⟨hle, hmod⟩
    obtain ⟨q, hqp, hq, hk⟩ := palindrome_infix_at_length hp hle hmod.symm
    exact h q (hqp.trans hi) hq hk

/-- **Two consecutive window sizes detect the whole threshold.** For words on any alphabet,
excluding palindromic factors at lengths `k` and `k + 1` excludes them at every length from
`k` onwards. At `k = 0` neither language contains any word.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 4(u), p. 23,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks to classify the binary language with cutoff three. The equivalence with two
consecutive window sizes for every cutoff, including zero, is proved here. -/
theorem avoidPalindromicFactors_Ici (k : ℕ) :
    avoidPalindromicFactors (Set.Ici k) = (avoidPalindromicFactors {k, k + 1} : Language α) := by
  ext w
  constructor
  · intro h p hi hp hk
    rcases hk with hlen | hlen
    · exact h p hi hp (by change k ≤ p.length; omega)
    · change p.length = k + 1 at hlen
      exact h p hi hp (by change k ≤ p.length; omega)
  · intro h p hi hp hle
    change k ≤ p.length at hle
    let n := if k % 2 = p.length % 2 then k else k + 1
    obtain ⟨q, hqp, hq, hn⟩ := palindrome_infix_at_length (n := n) hp
      (by dsimp [n]; split <;> omega) (by dsimp [n]; split <;> omega)
    apply h q (hqp.trans hi) hq
    rw [hn]
    dsimp [n]
    split <;> simp

private theorem regular_avoid_of_bounded [Finite α] {S : Set ℕ} {b : ℕ}
    (hb : ∀ n ∈ S, n ≤ b) : (avoidPalindromicFactors S : Language α).IsRegular := by
  let F : Language α := {p | p.Palindrome ∧ p.length ∈ S}
  have hF : F.IsRegular := IsRegular.of_length_le b fun p hp => hb p.length hp.2
  suffices avoidPalindromicFactors S = (⊤ * F * ⊤)ᶜ by
    rw [this]
    exact IsRegular.compl (IsRegular.mul (IsRegular.mul IsRegular.top hF) IsRegular.top)
  ext w
  constructor
  · intro h ⟨_, ⟨x, _, p, hp, rfl⟩, y, _, hxy⟩
    exact h p ⟨x, y, hxy⟩ hp.1 hp.2
  · intro h p ⟨x, y, hxy⟩ hp hlen
    exact h ⟨_, ⟨x, trivial, p, ⟨hp, hlen⟩, rfl⟩, y, trivial, hxy⟩

/-- **Finite-state recognition for a palindrome cutoff.** Over a finite alphabet, words
avoiding palindromic factors at lengths from `k` upwards form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 3,
Exercise 4(u), p. 23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks about `k = 3` over two letters; the result here allows all finite alphabets
and all natural cutoffs. -/
theorem isRegular_avoidPalindromicFactors_Ici [Finite α] (k : ℕ) :
    (avoidPalindromicFactors (Set.Ici k) : Language α).IsRegular := by
  rw [avoidPalindromicFactors_Ici]
  apply regular_avoid_of_bounded (b := k + 1)
  intro n hn
  rcases hn with rfl | hn
  · omega
  · exact le_of_eq hn

/-- **Finite-state recognition with a prescribed parity.** For a finite alphabet, the forbidden
palindromic factors may be restricted to lengths `k, k + 2, k + 4, …`; avoidance is regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 3,
Exercise 4(w), p. 23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The binary exercise uses `k = 2`; here the starting length, its parity and the finite alphabet
are unrestricted. -/
theorem isRegular_avoidPalindromicFactors_parity [Finite α] (k : ℕ) :
    (avoidPalindromicFactors {n | k ≤ n ∧ n % 2 = k % 2} : Language α).IsRegular := by
  rw [avoidPalindromicFactors_parity]
  exact regular_avoid_of_bounded (b := k) fun _ hn => le_of_eq hn

/-- **A doubled letter detects a positive even palindrome.** Over any alphabet, a word avoids
all positive even palindromic factors exactly when no two adjacent positions agree.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 3,
Exercise 4(w), p. 23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks about regularity for binary words; this criterion works on every alphabet. -/
theorem avoidPalindromicFactors_pos_even :
    avoidPalindromicFactors {n | 0 < n ∧ Even n} =
      ({w | ∀ a : α, ¬ [a, a] <:+: w} : Language α) := by
  have lengths : {n : ℕ | 0 < n ∧ Even n} = {n | 2 ≤ n ∧ n % 2 = 2 % 2} := by
    ext n
    simp only [Set.mem_ofPred_eq, Nat.even_iff]
    omega
  rw [lengths, avoidPalindromicFactors_parity]
  ext w
  constructor
  · intro h a ha
    exact h [a, a] ha (.cons_concat a .nil) rfl
  · intro h p hi hp hlen
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
    have hab : b = a := List.head_eq_of_cons_eq hp.reverse_eq
    exact h a (hab ▸ hi)

end Cslib.Language
