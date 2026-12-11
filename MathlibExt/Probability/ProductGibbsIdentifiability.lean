/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp

/-!
# Identifying finite Gibbs scores from an independent product

Changing just one coordinate of a configuration cancels the other sites in the log likelihood.
-/

@[expose] public section

namespace Real

open Finset

/-- **Identifiable contrasts of independent finite Gibbs distributions.**
For finite site and state types, a reference state `b`, and two arrays `f, g` of real scores,
the products of the sitewise softmax probabilities agree at every configuration if and only if
`f l x - f l b = g l x - g l b` at every site `l` and state `x`.

Sources: Ohlmann et al., *Quantifying the overall effect of biotic interactions on species
distributions along environmental gradients*, arXiv:2103.10433, Supplement S.2.1, proof of
Proposition 1 (log-probability contrasts); the arbitrary finite-score equivalence is derived here. -/
theorem prod_softmax_eq_iff_sub_eq {L X : Type*} [Fintype L] [Fintype X]
    (f g : L → X → ℝ) (b : X) :
    (∀ z : L → X, ∏ l, softmax (f l) (z l) = ∏ l, softmax (g l) (z l)) ↔
      ∀ l x, f l x - f l b = g l x - g l b := by
  classical
  letI : Nonempty X := ⟨b⟩
  constructor
  · intro h l x
    let z (k : L) := if k = l then x else b
    have contrast (u : L → X → ℝ) :
        log (∏ k, softmax (u k) (z k)) - log (∏ k, softmax (u k) b) = u l x - u l b := by
      rw [log_prod (fun k _ => (softmax_pos (u k) (z k)).ne'),
        log_prod (fun k _ => (softmax_pos (u k) b).ne'), ← sum_sub_distrib]
      calc
        _ = ∑ k : L, if k = l then u l x - u l b else 0 := by
          apply sum_congr rfl
          intro k _
          by_cases hk : k = l
          · subst k
            simp [z, log_softmax]
          · simp [z, hk]
        _ = _ := by simp
    rw [← contrast f, ← contrast g, h z, h (fun _ => b)]
  · intro h z
    apply prod_congr rfl
    intro l _
    have shift : f l = fun x => g l x + (f l b - g l b) := by
      funext x
      linarith [h l x]
    rw [shift, softmax_add_const]

end Real
