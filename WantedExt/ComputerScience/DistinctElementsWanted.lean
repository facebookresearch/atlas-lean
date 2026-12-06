/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Streaming.AMSSketch
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

@[expose] public section

open Finset

namespace MathlibExt.Probability.Streaming.DistinctElements

/-- The number of symbols with positive frequency. -/
noncomputable def distinctCount {n : ℕ} (l : List (Fin n)) : ℕ := by
  classical
  exact (univ.filter fun x => 0 < AMS.freq l x).card

/-- Binary expansion of the symbol `x + 1` in the fixed field basis. -/
noncomputable def embedSymbol {n d : ℕ}
    (basis : Module.Basis (Fin d) (ZMod 2) (GaloisField 2 d)) (x : Fin n) :
    GaloisField 2 d :=
  ∑ i : Fin d, (((x.val + 1) / 2 ^ i.val % 2 : ℕ) : ZMod 2) • basis i

/-- The length of the zero prefix of the polynomial coordinates, including `d` for zero. -/
noncomputable def trailingZeros {d : ℕ}
    (basis : Module.Basis (Fin d) (ZMod 2) (GaloisField 2 d))
    (z : GaloisField 2 d) : Fin (d + 1) := by
  classical
  let S := univ.filter fun k : Fin (d + 1) =>
    ∀ i : Fin d, i.val < k.val → basis.repr z i = 0
  exact ⟨S.sup Fin.val, Nat.lt_succ_of_le (Finset.sup_le fun k _ =>
    Nat.le_of_lt_succ k.isLt)⟩

/-- All retained data: the two hash parameters and the running maximum. -/
abbrev State (d : ℕ) := GaloisField 2 d × GaloisField 2 d × Fin (d + 1)

/-- Read one symbol, retaining the hash parameters and updating the maximum. -/
noncomputable def step {n d : ℕ}
    (basis : Module.Basis (Fin d) (ZMod 2) (GaloisField 2 d))
    (s : State d) (x : Fin n) : State d :=
  (s.1, s.2.1, max s.2.2 (trailingZeros basis (s.1 * embedSymbol basis x + s.2.1)))

/-- The state after one left-to-right pass, starting with maximum zero. -/
noncomputable def run {n d : ℕ}
    (basis : Module.Basis (Fin d) (ZMod 2) (GaloisField 2 d)) (l : List (Fin n))
    (a b : GaloisField 2 d) : State d :=
  l.foldl (step basis) (a, b, 0)

/-- The estimate obtained from the final maximum. -/
noncomputable def estimate {n d : ℕ}
    (basis : Module.Basis (Fin d) (ZMod 2) (GaloisField 2 d)) (l : List (Fin n))
    (a b : GaloisField 2 d) : ℝ :=
  (2 : ℝ) ^ (run basis l a b).2.2.val

/-- Failure probability for independent uniform parameters from the entire field. -/
noncomputable def failProb {n d : ℕ}
    (basis : Module.Basis (Fin d) (ZMod 2) (GaloisField 2 d))
    (l : List (Fin n)) (c : ℝ) : ℝ := by
  classical
  letI : Fintype (GaloisField 2 d) := Fintype.ofFinite _
  exact ((univ.filter fun ab : GaloisField 2 d × GaloisField 2 d =>
    estimate basis l ab.1 ab.2 / distinctCount l ∉ Set.Icc (1 / c) c).card : ℝ) /
      Fintype.card (GaloisField 2 d × GaloisField 2 d)

/-- **Constant-factor distinct-element estimation.** For `n ≥ 2`, choose the least `d` with
`n < 2^d` and a fixed polynomial basis of `GF(2^d)`. Symbols `x : Fin n` denote the integers
`x + 1`. Uniform independent `a,b` give the affine hash `h(x) = a*x+b`, including `a = 0`.
Counting low-degree zero coefficients gives the trailing-zero count, with `r(0) = d`.
The one-pass state retains `a,b` and the maximum `R`, and returns `2^R`. Its complete state
has an injective encoding into `3*d ≤ 6*log₂(n)` bits. For every nonempty stream and real
`c > 2`, the probability that `Y/F₀` is outside the closed interval `[1/c,c]` is at most
`2/c`, where `F₀` counts positive frequencies. The field basis and state encoding are fixed
before the stream and do not depend on `c` or `F₀`.

Source: N. Alon, Y. Matias and M. Szegedy, "The space complexity of approximating the frequency
moments", Journal of Computer and System Sciences 58(1):137–147 (1999), Proposition 2.3. -/
theorem_wanted constant_factor_estimation (n : ℕ) (hn : 2 ≤ n) :
    ∃ d : ℕ, n < 2 ^ d ∧ (∀ e : ℕ, e < d → 2 ^ e ≤ n) ∧
      ∃ (basis : Module.Basis (Fin d) (ZMod 2) (GaloisField 2 d))
        (γ : GaloisField 2 d) (encode : State d → BitVec (3 * d)),
        (∀ i : Fin d, basis i = γ ^ i.val) ∧ Function.Injective encode ∧
        3 * d ≤ 6 * Nat.log 2 n ∧ (trailingZeros basis 0).val = d ∧
        (∀ l : List (Fin n), l ≠ [] →
          1 ≤ distinctCount l ∧
          (∀ a b : GaloisField 2 d,
            (run basis l a b).1 = a ∧ (run basis l a b).2.1 = b ∧
            (run basis l a b).2.2.val = l.toFinset.sup (fun x =>
              (trailingZeros basis (a * embedSymbol basis x + b)).val) ∧
            estimate basis l a b = (2 : ℝ) ^ l.toFinset.sup (fun x =>
              (trailingZeros basis (a * embedSymbol basis x + b)).val)) ∧
          ∀ c : ℝ, 2 < c → failProb basis l c ≤ 2 / c)

end MathlibExt.Probability.Streaming.DistinctElements
