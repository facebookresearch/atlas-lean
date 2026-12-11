/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ApproximateNash

/-!
# A 1/2-approximate Nash equilibrium with supports of size two and one

In a bimatrix game with payoffs in `[0, 1]`, fix a row `i₀`, let `j₀` be a pure best response of
the column player to `i₀`, and let `i₁` be a pure best response of the row player to `j₀`. Then the
row player mixing `i₀` and `i₁` equally against the column `j₀` is a `1/2`-approximate Nash
equilibrium (`isAdditiveApproxBimatrixNash_half`).

## Main results

* `isAdditiveApproxBimatrixNash_half`: the pair is a `1/2`-approximate Nash equilibrium, so every
  such game with nonempty strategy sets has one with supports of size at most two and one.

## References

* J. Fearnley, M. Gairing, P. W. Goldberg and R. Savani, *Learning equilibria of games via payoff
  queries*, Journal of Machine Learning Research 16(39) (2015); numbering of arXiv:1302.3116v4
  (the version read): Theorem 5 with `i = 2`. They attribute the construction to C. Daskalakis,
  A. Mehta and C. H. Papadimitriou, *A note on approximate Nash equilibria*, Theoretical Computer
  Science 410(17) (2009) (not read).
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.HalfApproximateNash

open Convexity Finset
open LemkeHowsonWanted (bilinPayoff)

variable {M N : Type*} [Fintype M] [Fintype N]

-- The payoff of a pair of pure strategies.
private theorem bilinPayoff_single_single (C : M → N → ℝ) (i : M) (j : N) :
    bilinPayoff C (StdSimplex.single i) (StdSimplex.single j) = C i j := by
  classical
  simp [bilinPayoff, Finsupp.single_apply]

-- The payoff of a mixture of two rows against a pure column.
private theorem bilinPayoff_duple_single (C : M → N → ℝ) (i₀ i₁ : M) (j : N) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) :
    bilinPayoff C (StdSimplex.duple i₀ i₁ hs ht h) (StdSimplex.single j) =
      s * C i₀ j + t * C i₁ j := by
  classical
  simp [bilinPayoff, Finsupp.single_apply, add_mul, sum_add_distrib]

/-- **A 1/2-approximate Nash equilibrium with supports of size two and one.** Let $(A, B)$ be a
bimatrix game on finite strategy sets with payoffs in $[0, 1]$.
* Fix any row $i_0$, let $j_0$ be a pure best response of the column player to $i_0$, and let
  $i_1$ be a pure best response of the row player to $j_0$. Then the pair
  $\bigl(\tfrac12 e_{i_0} + \tfrac12 e_{i_1},\ e_{j_0}\bigr)$ is a $\tfrac12$-approximate Nash
  equilibrium: no pure deviation raises either player's expected payoff by more than $\tfrac12$.
* In particular, if both strategy sets are nonempty, the game has a $\tfrac12$-approximate Nash
  equilibrium whose supports have at most two and at most one strategies.

Here an approximate Nash equilibrium is `IsAdditiveApproxBimatrixNash`, and
$\tfrac12 e_{i_0} + \tfrac12 e_{i_1}$ is `StdSimplex.duple i₀ i₁`.

Source's version: Fearnley, Gairing, Goldberg and Savani prove this for $k \times k$ games with
$k \ge 3$ and payoffs in $[0, 1]$, with $i_0$ the first row, as the case $i = 2$ of their
Theorem 5, and attribute the construction to Daskalakis, Mehta and Papadimitriou (Theoretical
Computer Science 410(17) (2009)), not read. The other sizes of game and the sizes of the
supports are derived here.

Source: J. Fearnley, M. Gairing, P. W. Goldberg and R. Savani, *Learning equilibria of games via
payoff queries*, Journal of Machine Learning Research 16(39) (2015), 1305–1344; numbering of
arXiv:1302.3116v4 (the version read), <https://arxiv.org/abs/1302.3116>: Theorem 5 with $i = 2$
(p. 8). -/
public theorem isAdditiveApproxBimatrixNash_half (A B : M → N → ℝ)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ i j, B i j ∈ Set.Icc (0 : ℝ) 1) :
    (∀ (i₀ i₁ : M) (j₀ : N), (∀ j, B i₀ j ≤ B i₀ j₀) → (∀ i, A i j₀ ≤ A i₁ j₀) →
      IsAdditiveApproxBimatrixNash (1 / 2) A B
        (StdSimplex.duple i₀ i₁ (s := (1 / 2 : ℝ)) (t := 1 / 2) (by norm_num) (by norm_num)
          (by norm_num))
        (StdSimplex.single j₀)) ∧
    (Nonempty M → Nonempty N → ∃ (x : StdSimplex ℝ M) (y : StdSimplex ℝ N),
      IsAdditiveApproxBimatrixNash (1 / 2) A B x y ∧ x.weights.support.card ≤ 2 ∧
        y.weights.support.card ≤ 1) := by
  classical
  have hpair : ∀ (i₀ i₁ : M) (j₀ : N), (∀ j, B i₀ j ≤ B i₀ j₀) → (∀ i, A i j₀ ≤ A i₁ j₀) →
      IsAdditiveApproxBimatrixNash (1 / 2) A B
        (StdSimplex.duple i₀ i₁ (s := (1 / 2 : ℝ)) (t := 1 / 2) (by norm_num) (by norm_num)
          (by norm_num))
        (StdSimplex.single j₀) := by
    intro i₀ i₁ j₀ hj₀ hi₁
    refine ⟨by norm_num, fun i => ?_, fun j => ?_⟩
    · rw [bilinPayoff_single_single, bilinPayoff_duple_single]
      have h1 := hi₁ i
      have h2 := (hA i₁ j₀).2
      have h3 := (hA i₀ j₀).1
      linarith
    · rw [bilinPayoff_duple_single, bilinPayoff_duple_single]
      have h1 := hj₀ j
      have h2 := (hB i₁ j).2
      have h3 := (hB i₁ j₀).1
      linarith
  refine ⟨hpair, fun hM hN => ?_⟩
  obtain ⟨i₀⟩ := hM
  obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ (fun j => B i₀ j) (univ_nonempty (α := N))
  obtain ⟨i₁, -, hi₁⟩ := exists_max_image univ (fun i => A i j₀) ⟨i₀, mem_univ _⟩
  refine ⟨_, _, hpair i₀ i₁ j₀ (fun j => hj₀ j (mem_univ j)) (fun i => hi₁ i (mem_univ i)),
    ?_, ?_⟩
  · simp only [StdSimplex.weights_duple]
    calc (Finsupp.single i₀ (1 / 2 : ℝ) + Finsupp.single i₁ (1 / 2)).support.card
        ≤ ({i₀, i₁} : Finset M).card := card_le_card fun a ha => by
          have := Finsupp.support_add ha
          rcases mem_union.1 this with h | h
          · rw [Finsupp.support_single_subset h |> mem_singleton.1]
            exact mem_insert_self _ _
          · rw [Finsupp.support_single_subset h |> mem_singleton.1]
            exact mem_insert_of_mem (mem_singleton_self _)
      _ ≤ 2 := card_le_two
  · simp

end MathlibExt.GameTheory.HalfApproximateNash
