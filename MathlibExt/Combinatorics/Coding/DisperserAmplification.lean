/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic

/-!
# Amplifying Hamming distance with a disperser

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5, Definitions 11.5.1 and 11.5.3 and Lemma 11.5.6, pp. 218–220.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.Disperser

open Finset

variable {L R A : Type*} {d : ℕ}

/-- **Graph amplification of a word.** Each right vertex outputs the tuple of symbols on
its ordered list of $d$ left neighbors.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5, Definition 11.5.1, p. 218, for the binary input alphabet and
$c$-left-regular, $d$-right-regular ordered bipartite graphs; this definition also allows other
alphabets and any ordered list of $d$ left neighbors at each right vertex. -/
def amplify (neighbor : R → Fin d → L) (x : L → A) (v : R) : Fin d → A :=
  fun j ↦ x (neighbor v j)

private lemma dist_eq_neighborhood [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq A]
    (neighbor : R → Fin d → L) (x y : L → A) :
    hammingDist (amplify neighbor x) (amplify neighbor y) =
      #{v : R | ∃ j, neighbor v j ∈ univ.filter (fun u ↦ x u ≠ y u)} := by
  unfold hammingDist
  congr 1
  apply filter_congr
  intro v _
  simp only [mem_filter, mem_univ, true_and]
  exact Function.ne_iff

/-- **Distance amplification by a disperser.** Suppose pairs of distinct words in a
length-$n$ code differ in at least $\gamma n$ positions. If every left set of at least
$\gamma n$ positions reaches at least $(1-\varepsilon)m$ right vertices, distinct amplified
words differ in at least $(1-\varepsilon)m$ of the $m$ output blocks.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5, Lemma 11.5.6, p. 220, for binary linear codes and biregular
graphs. This version requires only the indicated separation and neighborhood hypotheses. -/
theorem distance_amplification [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq A]
    (neighbor : R → Fin d → L) (C : Set (L → A)) (γ ε : ℝ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → γ * Fintype.card L ≤ (hammingDist x y : ℝ))
    (hG : ∀ S : Finset L, γ * Fintype.card L ≤ S.card →
      (1 - ε) * Fintype.card R ≤ (#{v : R | ∃ j, neighbor v j ∈ S} : ℝ)) :
    ∀ a ∈ amplify neighbor '' C, ∀ b ∈ amplify neighbor '' C, a ≠ b →
      (1 - ε) * Fintype.card R ≤ (hammingDist a b : ℝ) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  rw [dist_eq_neighborhood]
  exact hG _ (hC x hx y hy (fun he ↦ hxy (congrArg (amplify neighbor) he)))

end MathlibExt.Combinatorics.Coding.Disperser
