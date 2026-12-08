/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.InformationTheory.Hamming
public import MathlibExt.Computability.CommunicationComplexity.Minimax

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Computability.CommunicationComplexity.GapHammingDistanceWanted

/-- **Gap-Hamming Distance promise problem** `GHD(n, g)`: Alice holds `x` and Bob holds `y`,
where both are Boolean words of length `n`. The missing predicate `solves P ε` says that
public-coin protocol `P` outputs `true` when their Hamming distance is at least `n / 2 + g`
and `false` when it is at most `n / 2 - g`, with error at most `ε` on each promised input.
Inputs satisfying neither inequality are unconstrained. If the thresholds overlap, both
correctness obligations apply; no positive-gap assumption is imposed by this specification.

The shared random string is uniform on the finite, nonempty type `R`. Length and distance
are cast to the reals before division or subtraction. Unlike the total-function specification
of `randComplexity`, error bounds here are required only under the respective promises.

Sources: P. Indyk and D. Woodruff, "Tight lower bounds for the distinct elements problem",
FOCS (2003), pp. 283–288, https://doi.org/10.1109/SFCS.2003.1238202;
A. Chakrabarti and O. Regev, "An optimal lower bound on the communication complexity of
Gap-Hamming-Distance", SIAM Journal on Computing 41(5) (2012), pp. 1299–1317,
https://doi.org/10.1137/120861072. -/
def_wanted gapHammingDistance (n : ℕ) (g : ℝ) (R : Type*) [Fintype R] [Nonempty R] :
    { solves : PublicCoinProtocol (Fin n → Bool) (Fin n → Bool) R → ℝ → Prop //
      ∀ (P : PublicCoinProtocol (Fin n → Bool) (Fin n → Bool) R) (ε : ℝ),
        solves P ε ↔ ∀ (x y : Fin n → Bool),
          ((n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) →
            (P.errorProb (fun _ _ => true) x y : ℝ) ≤ ε) ∧
          ((hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g →
            (P.errorProb (fun _ _ => false) x y : ℝ) ≤ ε) }

end MathlibExt.Computability.CommunicationComplexity.GapHammingDistanceWanted
