/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace Cslib.CollatzFunctionsWanted

/-- The generalized Collatz problem for a given Collatz function asks whether every positive
starting value reaches `1`, allowing zero iterations.
Source: B. Poonen, "Undecidable problems: a sampler", arXiv:1204.0299v2, Section 10.2. -/
def generalizedCollatzProblem (f : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, 0 < x → ∃ i : ℕ, (f^[i]) x = 1

/-- A Collatz function is specified by a positive period `p` and rational coefficient families
`a`, `b`, indexed by the residues `i < p`. On each residue class it sends `n` to `a i * n + b i`.
The hypothesis requires these affine values to be natural numbers for every natural input,
including zero; the returned function satisfies the equations exactly in `ℚ`.
Its generalized Collatz problem is `generalizedCollatzProblem`.
Source: J. Endrullis, C. Grabmayer and D. Hendriks, "Complexity of Fractran and productivity",
arXiv:0903.4366v3, paragraph after Theorem 2.2; doi:10.1007/978-3-642-02959-2_28. -/
public def_wanted collatzFunction (p : ℕ) (hp : 1 ≤ p) (a b : Fin p → ℚ)
    (h_nat : ∀ (n : ℕ) (i : Fin p), Nat.ModEq p n i.val →
      ∃ m : ℕ, (m : ℚ) = a i * (n : ℚ) + b i) :
    {f : ℕ → ℕ // ∀ (n : ℕ) (i : Fin p), Nat.ModEq p n i.val →
      (f n : ℚ) = a i * (n : ℚ) + b i}

end Cslib.CollatzFunctionsWanted
