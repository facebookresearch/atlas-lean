/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Cslib.RazborovSmolenskyApproximationWanted

open Cslib.Complexity.Classes

/-- **Razborov–Smolensky polynomial approximation.** A nonempty, well-formed circuit
on `n` Boolean inputs with at most `s` gates, depth at most `d`, and only modulus-`p`
modular gates, where `p` is prime, has a polynomial over `ZMod p` of total degree at
most `((p - 1) * ℓ) ^ d` for every `ℓ ≥ 1`. Its error set `E` satisfies
`2 ^ ℓ * E.ncard ≤ s * 2 ^ n`, the exact form of the bound `s * 2 ^ (n - ℓ)`
even when `ℓ > n`.

The output is the last gate; nonemptiness makes the default Boolean value irrelevant.
Size counts all gates, including inputs and constants, and these have depth zero.
Input and output Booleans are embedded as `0` and `1` in the field.

If `4 * s ≤ 2 ^ ℓ`, agreement holds on at least three quarters of all inputs.
Since `s ≥ 1`, choosing `ℓ = Nat.log2 s + 3` satisfies this condition, including
at `s = 1`, and gives degree at most `((p - 1) * (Nat.log2 s + 3)) ^ d`.
For fixed `p` and `d`, this is `O((log s) ^ d)` as `s` tends to infinity.

Sources: R. Smolensky, "Algebraic methods in the theory of lower bounds for Boolean
circuit complexity", *Proceedings of the 19th ACM STOC* (1987); R. Williams,
*CS294 lecture notes: AC0 with parity gates and the polynomial method* (2018),
https://people.csail.mit.edu/rrw/cs294-2018/ac0-parity2.txt.
-/
public theorem_wanted razborov_smolensky_approximation_wanted
    (p n d s : ℕ) (C : List (ACGate n))
    (hp : p.Prime) (hne : C ≠ [])
    (hwf : WellFormedCircuit C) (hmod : ModOnly p C)
    (hsize : C.length ≤ s) (hdepth : circuitDepth C ≤ d) :
    ∀ (ℓ : ℕ), 1 ≤ ℓ → ∃ P : MvPolynomial (Fin n) (ZMod p),
      let E : Set (Fin n → Bool) :=
        {x | MvPolynomial.eval (fun i => ((x i).toNat : ZMod p)) P ≠
          (((circuitEval C x).getLast?.getD false).toNat : ZMod p)}
      P.totalDegree ≤ ((p - 1) * ℓ) ^ d ∧
        2 ^ ℓ * E.ncard ≤ s * 2 ^ n ∧
        (4 * s ≤ 2 ^ ℓ → 3 * 2 ^ n ≤ 4 * Eᶜ.ncard)

end Cslib.RazborovSmolenskyApproximationWanted
