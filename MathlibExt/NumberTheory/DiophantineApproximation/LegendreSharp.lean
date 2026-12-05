/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`AxQM/ToMathlib/NumberTheory/DiophantineApproximation/LegendreSharp.lean` (Axiomatic-AI/AxQM,
branch `independent`, commit 2ccf167efca86eb5164f1df8cedb72b84626b479):
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Winston Yin, Frank Koppens

The adapted portion is the statement of `not_forall_exists_convs_eq_of_abs_sub_le` and its
docstring, which AxQM states, without proof, as `Real.not_forall_exists_convs_eq_of_abs_sub_le`.
Changes made: the theorem is renamed into this file's namespace; its docstring keeps AxQM's title
and first paragraph and replaces the rest: it identifies the refuted statement with Theorem 5.1 as
AxQM's formalization reads it, names the continued fraction the statement reads, gives a
counterexample, Mathlib's strict form, the source's own version of the theorem and the form of its
bound as a thesis states it, and ends with a `Source:` paragraph; the proof is new. The attribution
notices of AxQM's NOTICE file that pertain to this statement are reproduced in
`WantedExt/Sources/AxQM.md`.
-/
module

public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions

/-!
# Sharpness of Legendre's theorem on continued-fraction convergents

Legendre's theorem says that a rational `q` with `|ξ - q| < 1 / (2 * q.den ^ 2)` is a convergent
of the continued fraction of the real number `ξ` (`Real.exists_convs_eq_rat` in Mathlib). The
strict inequality cannot be relaxed to `≤`: for `ξ = 3 / 2` and `q = 2` equality holds, but the
convergents of `3 / 2 = [1; 2]` are `1` and `3 / 2`.

## Main results

* `not_forall_exists_convs_eq_of_abs_sub_le`: the non-strict form of Legendre's theorem fails
  for the continued fractions `GenContFract.of ξ` (Nielsen and Chuang, Theorem 5.1, read with its
  non-strict hypothesis).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DiophantineApproximation.LegendreSharp

open GenContFract Real

-- The convergents of `3 / 2 = [1; 2]` are `1` and then `3 / 2`.
private theorem convergent_three_halves (n : ℕ) :
    (3 / 2 : ℝ).convergent n = if n = 0 then 1 else 3 / 2 := by
  have hfloor : ⌊(3 / 2 : ℝ)⌋ = 1 := by norm_num [Int.floor_eq_iff]
  cases n with
  | zero => simp [convergent_zero, hfloor]
  | succ n =>
    have hfract : (Int.fract (3 / 2 : ℝ))⁻¹ = ((2 : ℤ) : ℝ) := by
      rw [Int.fract, hfloor]
      norm_num
    rw [convergent_succ, hfract, convergent_of_int, hfloor]
    norm_num

/-- **Sharpness of Legendre's Theorem.** The strict inequality cannot be relaxed to `≤`: it is
*not* true that every rational `q` with `|ξ - q| ≤ 1 / (2 * q.den ^ 2)` is a convergent of `ξ`.

The refuted statement is Nielsen and Chuang's Theorem 5.1 as AxQM's formalization reads it, with its
non-strict hypothesis `≤` and with the convergents of the continued fraction that the continued
fractions algorithm computes for `ξ`, `GenContFract.of ξ`. For instance, `ξ = 3 / 2 = [1; 2]` and
`q = 2` attain equality, `|3 / 2 - 2| = 1 / 2 = 1 / (2 * 1 ^ 2)`, but the convergents of `3 / 2` are
`1` and `3 / 2`; `2` is a convergent of the other expansion `3 / 2 = [1; 1, 1]`. With the strict
inequality the statement holds for every real `ξ`: that is Legendre's theorem,
`Real.exists_convs_eq_rat` in Mathlib (`Real.exists_rat_eq_convergent` for `Real.convergent`).

Nielsen and Chuang's Theorem 5.1 (Cambridge University Press, 2000) supposes that `s / r` is a
rational number satisfying their bound (5.48), and concludes that `s / r` is a convergent of the
continued fraction for the number in that bound, and thus can be computed using the continued
fractions algorithm. A. Cavion's bachelor's thesis (University of Padua, academic year 2023/2024,
Theorem 2.2.1), citing the 2010 edition, states that bound as `|s / r - φ| ≤ 1 / (2 * r ^ 2)`. The
example above (`φ = 3 / 2`, `s / r = 2`) meets that bound with equality, and the theorem fails for
it when the continued fraction for `φ` is the one that algorithm computes.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
University Press, 2000, p. 229 as cited by AxQM's formalization, for Theorem 5.1; A. Cavion, *Tensor
network simulation of Shor’s algorithm for prime factorization*, bachelor's thesis, University of
Padua, academic year 2023/2024, Theorem 2.2.1, for the form of its bound; its failure with the
non-strict hypothesis is stated, without proof, by Axiomatic AI as
`Real.not_forall_exists_convs_eq_of_abs_sub_le` in
`AxQM/ToMathlib/NumberTheory/DiophantineApproximation/LegendreSharp.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band small).
-/
theorem not_forall_exists_convs_eq_of_abs_sub_le :
    ¬ ∀ (ξ : ℝ) (q : ℚ), |ξ - (q : ℝ)| ≤ 1 / (2 * (q.den : ℝ) ^ 2) →
      ∃ n, (GenContFract.of ξ).convs n = (q : ℝ) := by
  intro h
  -- `ξ = 3 / 2` and `q = 2` meet the non-strict bound with equality.
  obtain ⟨n, hn⟩ := h (3 / 2) 2 (by norm_num)
  rw [convs_eq_convergent, convergent_three_halves] at hn
  split_ifs at hn <;> norm_num at hn

end MathlibExt.NumberTheory.DiophantineApproximation.LegendreSharp
