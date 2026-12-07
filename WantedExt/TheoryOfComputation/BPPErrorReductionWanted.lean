/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Probability.HoeffdingBinomialLowerTail

@[expose] public section

namespace Cslib.BPPErrorReductionWanted

open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Classes

/-- Probability that the verifier agrees with the decision problem on input `x`,
using a uniformly random string of `m` independent Boolean coins. -/
noncomputable def correctnessProbability (R : List Bool × List Bool → Bool)
    (L : DecisionProblem) (x : List Bool) (m : ℕ) : ℝ :=
  (Set.ncard {r : Fin m → Bool | R (x, List.ofFn r) = L x} : ℝ) / (2 : ℝ) ^ m

/-- The canonical polynomial-time random-coin verifier class with error at most
`ε n` on every input of length `n`, for both possible answers. -/
def BPPWithError (ε : ℕ → ℝ) : DecisionComplexityClass :=
  {L | ∃ q : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    IsPolyTime R ∧ ∀ x,
      1 - ε x.length ≤ correctnessProbability R L x (q.eval x.length)}

/-- **Error reduction for BPP.** Suppose a polynomial-time probabilistic verifier
`R`, using `q(|x|)` random bits, decides `L` correctly with probability at least
`1/2 + 1/p(|x|)` on every input, where `p(n) ≥ 2` for every natural `n`.
For every real constant `d > 0`, there is a polynomial-time probabilistic verifier
whose error on every input `x` is at most `2^(-|x|^d)`.
Consequently the usual error `1/3` in `BPP` can be replaced by this error function,
or by any fixed real error strictly between `0` and `1/2`.

The polynomial `p` has real coefficients; the random-bit length polynomial `q`
has natural coefficients, as in the canonical definition of `BPP`. The proof
sketch takes the majority of `ceil(8 * p(|x|)^2 * |x|^d)` independent runs and
uses the Hoeffding lower-tail bound. The statement records the existence and
class equivalences, without prescribing a machine's exact repetition schedule
for arbitrary real constants. All bounds include the empty input, where the
exponential error is `1`; the class equivalences permit correction on finitely
many short inputs.

Source: S. Arora and B. Barak, _Computational Complexity: A Modern Approach_,
web draft of 2007-01-08, `https://theory.cs.princeton.edu/complexity/`,
Theorem 7.10 (error reduction) and its proof. -/
theorem_wanted bpp_error_reduction :
    (∀ (L : DecisionProblem) (p : Polynomial ℝ) (q : Polynomial ℕ)
        (R : List Bool × List Bool → Bool)
        (hp : ∀ n : ℕ, 2 ≤ p.eval (n : ℝ))
        (hR : IsPolyTime R)
        (hcorrect : ∀ x, 1 / 2 + 1 / p.eval (x.length : ℝ) ≤
          correctnessProbability R L x (q.eval x.length))
        (d : ℝ) (hd : 0 < d),
      L ∈ BPPWithError (fun n => (2 : ℝ) ^ (-((n : ℝ) ^ d)))) ∧
    (∀ (d : ℝ) (hd : 0 < d),
      BPP = BPPWithError (fun n => (2 : ℝ) ^ (-((n : ℝ) ^ d)))) ∧
    (∀ (ε : ℝ) (hε : 0 < ε) (hεhalf : ε < 1 / 2),
      BPP = BPPWithError (fun _ => ε))

end Cslib.BPPErrorReductionWanted
