/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NontrivialCircuitAnalysis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.NontrivialCircuitSATWanted

open NontrivialCircuitAnalysis
open MetaMathlibExt (BitstringEncoding)
open MetaMathlibExt.Complexity.NPComplete.CircuitSat (CircuitSatInstance CircuitSatFeasible)

/-- Polynomial or `2^(n^o(1))` size bounds. The latter are eventually bounded
by `2^(n^ε)` for every positive real `ε`. Polynomial degrees may be real. -/
def AllowedSizeBound (s : ℕ → ℕ) : Prop :=
  (∃ (a c : ℝ), 0 ≤ a ∧ 0 < c ∧
    ∃ N : ℕ, ∀ n ≥ N, (s n : ℝ) ≤ c * (n : ℝ) ^ a) ∨
  (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    (s n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε))

/-- Every nontrivial deterministic SAT algorithm for a projection-closed
circuit class, under a polynomial or `2^(n^o(1))` size promise, also solves
half-density Gap-UNSAT with the same machine and the same `2^n / n^ω(1)`
time budget. Existence of the SAT algorithm is assumed, not asserted.

`InScope` restricts both execution and correctness to well-formed class
members with at most `s n` gates. The existing circuit encoding clears
unused gate fields. Projection closure permits simultaneous constants and
variable substitutions with arbitrary target arity. `SavesEveryPolynomial`
expresses the unbounded polynomial saving using eventual inequalities.
`IsGapUNSATAnswer` rejects count zero and accepts when twice the satisfying
assignment count is at least `2^n`, including `n = 0`; intermediate counts
carry no correctness obligation. This is the Gap-UNSAT specification of
derandomization, rather than additive acceptance-probability estimation.

Sources: R. Williams, “Improving exhaustive search implies superpolynomial
lower bounds”, SIAM Journal on Computing 42 (2013), 1218–1244;
R. Williams, “Nonuniform ACC circuit lower bounds”, Journal of the ACM 61
(2014); L. Chen, X. Lyu, and R. Williams, “Almost-everywhere circuit lower
bounds from non-trivial derandomization”, FOCS (2020), ECCC TR20-150.
The half-density promise is the convention here; Chen–Lyu–Williams use a
one-third threshold in §1.1. -/
theorem_wanted nontrivialSAT_is_nontrivialDerandomization
    (C : Set CircuitSatInstance) (s : ℕ → ℕ)
    (hprojections : ClosedUnderProjections C) (hsize : AllowedSizeBound s)
    (M : Turing.TM2ComputableAux Bool Bool) (time : ℕ → ℕ)
    (htime : SavesEveryPolynomial time)
    (hSAT : ∀ c, InScope C s c → ∃ b : Bool,
      (b = true ↔ CircuitSatFeasible c) ∧
      Nonempty (Turing.TM2OutputsInTime M.tm
        ((circuitInputEncoding c).map M.inputAlphabet.invFun)
        (some ((BitstringEncoding.bitEncode b).map M.outputAlphabet.invFun)) (time c.1))) :
    ∀ c, InScope C s c → ∃ b : Bool, IsGapUNSATAnswer c b ∧
      Nonempty (Turing.TM2OutputsInTime M.tm
        ((circuitInputEncoding c).map M.inputAlphabet.invFun)
        (some ((BitstringEncoding.bitEncode b).map M.outputAlphabet.invFun)) (time c.1))

end Cslib.Complexity.NontrivialCircuitSATWanted
