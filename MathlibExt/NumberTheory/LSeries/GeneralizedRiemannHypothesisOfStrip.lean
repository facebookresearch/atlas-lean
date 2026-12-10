/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.PrimitiveDirichletLFunctionZeros
public import MathlibExt.NumberTheory.LSeries.GeneralizedRiemannHypothesis

/-!
# The Generalized Riemann Hypothesis from its critical-strip form

The statement `generalized_riemann_hypothesis` of
`MathlibExt/NumberTheory/LSeries/GeneralizedRiemannHypothesis.lean` follows from the statement
that every zero `s` with `0 < s.re < 1` of the `L`-function of a primitive Dirichlet character
satisfies `s.re = 1 / 2`, stated with exactly the type of the theorem
`LFunction_eq_zero_re_of_isPrimitive` of A. Sutherland's verification record.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.RiemannHypothesisWanted

/-- **The Generalized Riemann Hypothesis from its critical-strip form.** If, for every modulus `N`
with `NeZero N`, every primitive Dirichlet character `χ` modulo `N` and every `s : ℂ` with
`0 < s.re`, `s.re < 1` and `DirichletCharacter.LFunction χ s = 0`, one has `s.re = 1 / 2`, then
`generalized_riemann_hypothesis` holds.

The hypothesis `H` has exactly the type of the theorem `LFunction_eq_zero_re_of_isPrimitive`
that A. Sutherland's record "Verification files for the Lean proof of the Riemann Hypothesis" (page
last updated 27 November 2026, "What was verified", item 5) gives "exactly as they appear in the
challenge file, which imports only Mathlib":

```
theorem LFunction_eq_zero_re_of_isPrimitive :
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
```

The record's build used Lean v4.33.1 and Mathlib v4.33.1; here the same source text is
elaborated against the Lean and Mathlib that this library pins. The proof applies `H` to the
zeros that `MetaMathlibExt.re_pos_and_re_lt_one_of_LFunction_eq_zero` places in the strip
`0 < s.re < 1`: every zero of the `L`-function of a primitive Dirichlet character that is not the
cast of an integer in `trivialZeros χ`.

Source: A. Sutherland, Verification files for the Lean proof of the Riemann Hypothesis,
https://math.mit.edu/~drew/grh/, page last updated 2026-11-27 17:27 UTC, read on
7 December 2026. -/
theorem generalized_riemann_hypothesis_of_strip
    (H : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    generalized_riemann_hypothesis := by
  unfold generalized_riemann_hypothesis
  intro q _ χ hχ s hs hnt
  obtain ⟨h0, h1⟩ := MetaMathlibExt.re_pos_and_re_lt_one_of_LFunction_eq_zero hχ hs hnt
  exact H q χ hχ s h0 h1 hs

end MathlibExt.NumberTheory.RiemannHypothesisWanted
