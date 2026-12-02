/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.LinearCode
public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic
import Batteries.Util.ProofWanted
import Mathlib.Algebra.Field.ZMod

/-!
# Generalized Singleton bounds for list decoding

The finite bounds take the actual integer Hamming radius `e`; for a ball of relative radius
`ρ`, this is the natural floor of `ρ * n`. Integer division by the positive list size takes the
second floor. In particular, no fractional error is rounded up to an additional symbol.

## References

* C. Shangguan and I. Tamo, *Combinatorial list-decoding of Reed–Solomon codes beyond the
  Johnson radius*, STOC 2020, Theorem 1.2, <https://arxiv.org/abs/1911.01502>.
-/

public section

open Cslib.CodingTheory Filter

namespace MathlibExt.Combinatorics.Coding.ListDecoding

universe u

/-- **Generalized Singleton bounds for list decoding.** Fix a positive list size `L`.
For the finite bounds let `e` be the integer Hamming radius and put `a = ⌊(L+1)e/L⌋`.

* Over a nonempty finite alphabet of size `q`, if every ball of radius `e` contains at most
  `L` words of a length-`n` code `C` and `a ≤ n`, then `|C| ≤ L·q^(n−a)`.
  At `L = 1`, `a = 2e`, so the bound becomes `|C| ≤ q^(n−2e)`.
* Over a finite field of size `q > L`, a length-`n` linear code with the same list-decoding
  and radius hypotheses has dimension at most `n − a`.
* Fix an alphabet of size `q ≥ 2` and a relative radius `0 ≤ ρ ≤ 1`. Set `eₙ = ⌊ρn⌋`.
  Suppose that for all sufficiently large `n`, the code `Cₙ` is nonempty, every ball of
  radius `eₙ` contains at most `L` of its words, and `⌊(L+1)eₙ/L⌋ ≤ n`. Then for every
  `δ > 0`, all sufficiently large `n` satisfy `ρ ≤ L/(L+1) · (1 − log_q(|Cₙ|)/n) + δ`.

Source: C. Shangguan and I. Tamo, *Combinatorial list-decoding of Reed–Solomon codes beyond
the Johnson radius*, Theorem 1.2, <https://arxiv.org/abs/1911.01502>. -/
theorem_wanted generalizedSingletonBounds (L : ℕ) (hL : 0 < L) :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] [Nonempty α] (n e : ℕ)
      (C : Finset (Fin n → α)), IsListDecodable C e L → (L + 1) * e / L ≤ n →
      C.card ≤ L * Fintype.card α ^ (n - (L + 1) * e / L)) ∧
    (∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F] (n e : ℕ)
      (C : LinearCode F (Fin n)) [DecidablePred (· ∈ C)], L < Fintype.card F →
      IsListDecodable (Finset.univ.filter (· ∈ C)) e L → (L + 1) * e / L ≤ n →
      Module.finrank F C ≤ n - (L + 1) * e / L) ∧
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (ρ : ℝ) (C : (n : ℕ) → Finset (Fin n → α)),
      1 < Fintype.card α → 0 ≤ ρ → ρ ≤ 1 →
      (∀ᶠ n in atTop, (C n).Nonempty ∧ IsListDecodable (C n) ⌊ρ * n⌋₊ L ∧
        (L + 1) * ⌊ρ * n⌋₊ / L ≤ n) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
        ρ ≤ (L : ℝ) / (L + 1) * (1 - Real.logb (Fintype.card α) (C n).card / n) + δ)

-- At q = L = 2 and n = e = 1 the full binary code is list decodable, but its dimension
-- exceeds the proposed linear bound. Dropping q > L would therefore change the theorem.
example :
    IsListDecodable (Finset.univ : Finset (Fin 1 → ZMod 2)) 1 2 ∧
    ¬ Module.finrank (ZMod 2) (⊤ : LinearCode (ZMod 2) (Fin 1)) ≤ 1 - (2 + 1) * 1 / 2 := by
  constructor
  · intro y
    calc
      _ ≤ (Finset.univ : Finset (Fin 1 → ZMod 2)).card := Finset.card_filter_le ..
      _ = 2 := by decide
  · simp [finrank_top]

end MathlibExt.Combinatorics.Coding.ListDecoding
