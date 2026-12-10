/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.HQC
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

namespace Cslib.Complexity

open scoped BigOperators
open Cslib.Crypto.HQC (NANDCircuit)

/-- **Existence of non-explicit pseudorandom generators.** There is an absolute $C>0$ such that
for positive circuit size bound $T$, error $\varepsilon>0$, output length $m\le T$, and seed
length $\ell>C(\log_2 T+\log_2(1/\varepsilon))$, a function from $\ell$ bits to $m$ bits
fools every single-output NAND circuit with at most $T$ gates: its acceptance probabilities
on a uniform seed's image and on a uniform $m$-bit input differ by strictly less than
$\varepsilon$. The same generator works for every circuit. No efficiency of the generator
is asserted.

Source: B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
Definition 20.9, p. 571, and Lemma 20.12, p. 577. -/
public theorem_wanted exists_nonexplicit_prg :
    ∃ C : ℝ, 0 < C ∧ ∀ (T ℓ m : ℕ) (ε : ℝ), 0 < T → 0 < ε → m ≤ T →
      C * (Real.logb 2 T + Real.logb 2 (1 / ε)) < ℓ →
      ∃ G : (Fin ℓ → Bool) → Fin m → Bool, ∀ D : NANDCircuit m 1, D.gates.length ≤ T →
        |(𝔼 s : Fin ℓ → Bool, if D.eval (G s) 0 then (1 : ℝ) else 0) -
          (𝔼 r : Fin m → Bool, if D.eval r 0 then (1 : ℝ) else 0)| < ε

end Cslib.Complexity
