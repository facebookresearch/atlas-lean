/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace InformationTheory

open MathlibExt.Combinatorics.Coding.ListDecoding

/-- **Generalized Singleton bound for list decoding.** A finite code over a nonempty alphabet
of size `q`, list decodable from `e` errors with list size `L ≥ 1`, satisfies
`|C| ≤ L * q^(n - a)` for `a = ⌊(L + 1)e/L⌋ ≤ n`. For a linear code over a field of size
`q > L`, its dimension is at most `n - a`. The condition `q > L` is essential: the full binary
length-one code with `L = 2` and `e = a = 1` has dimension one.

For `e = ⌊ρn⌋`, `ρ ≥ 0`, positive length, nonempty code and `q ≥ 2`, the rate
`R = log_q |C| / n` satisfies the explicit finite-length bound
`ρ ≤ L/(L + 1) * (1 - R) + (L/(L + 1) * (log_q L + 1) + 1)/n`.
For fixed `q` and `L`, the final term tends to zero, giving the asymptotic bound.
The case `L = 1` recovers the Singleton bound.

Source: Chong Shangguan and Itzhak Tamo, "Combinatorial list-decoding of Reed-Solomon codes
beyond the Johnson radius", STOC 2020, arXiv:1911.01502, Theorem 1.2, equations (1) and (2),
for the size and dimension bounds. The source does not prove the finite-length rate bound. -/
theorem_wanted generalizedSingletonBound
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {n q e L a : ℕ} (C : Finset (Fin n → α))
    (hq : Fintype.card α = q) (hL : 1 ≤ L)
    (ha : a = (L + 1) * e / L) (han : a ≤ n)
    (hdec : IsListDecodable C e L) :
    C.card ≤ L * q ^ (n - a) ∧
      (∀ (inst : Field α),
        letI := inst
        ∀ (D : Submodule α (Fin n → α))
          (hlinear : ∀ c, c ∈ C ↔ c ∈ D) (hqL : L < q),
          Module.finrank α D ≤ n - a) ∧
      (∀ (ρ : ℝ) (hρ : 0 ≤ ρ) (he : e = ⌊ρ * (n : ℝ)⌋₊)
          (hn : 0 < n) (hC : C.Nonempty) (hq₂ : 2 ≤ q),
        let R := Real.logb (q : ℝ) (C.card : ℝ) / (n : ℝ)
        ρ ≤ (L : ℝ) / ((L : ℝ) + 1) * (1 - R) +
          ((L : ℝ) / ((L : ℝ) + 1) * (Real.logb (q : ℝ) (L : ℝ) + 1) + 1) /
            (n : ℝ))

end InformationTheory
