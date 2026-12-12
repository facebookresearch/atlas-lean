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

/-- **Bounded-error public-coin protocols for Gap-Hamming Distance.**
Let $n$ be a natural number, let $g$ and $\varepsilon$ be real, and let $P$ be a two-party
protocol whose shared random seed is uniform on a finite nonempty set. The predicate holds
for $P$ and $\varepsilon$ precisely when the following conditions hold for every pair of
$n$-bit words $x,y$, with $d$ their Hamming distance:

- If $d \ge n/2 + g$, the probability that $P$ outputs false is at most $\varepsilon$.
- If $d \le n/2 - g$, the probability that $P$ outputs true is at most $\varepsilon$.

The thresholds are real. Inputs satisfying neither inequality impose no restriction;
if both inequalities hold, both error bounds apply.

Source: P. Indyk and D. Woodruff, “Tight lower bounds for the distinct elements problem,”
FOCS (2003), https://doi.org/10.1109/SFCS.2003.1238202 (background).

Source: A. Chakrabarti and O. Regev, “An optimal lower bound on the communication
complexity of Gap-Hamming-Distance,” SIAM Journal on Computing 41(5) (2012), 1299–1317,
https://doi.org/10.1137/120861072. The abstract states the promise for $g = \sqrt{n}$;
it does not state the overlapping-threshold convention. -/
def_wanted gapHammingDistance (n : ℕ) (g : ℝ) (R : Type*) [Fintype R] [Nonempty R] :
    { solves : PublicCoinProtocol (Fin n → Bool) (Fin n → Bool) R → ℝ → Prop //
      ∀ (P : PublicCoinProtocol (Fin n → Bool) (Fin n → Bool) R) (ε : ℝ),
        solves P ε ↔ ∀ (x y : Fin n → Bool),
          ((n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) →
            (P.errorProb (fun _ _ => true) x y : ℝ) ≤ ε) ∧
          ((hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g →
            (P.errorProb (fun _ _ => false) x y : ℝ) ≤ ε) }

end MathlibExt.Computability.CommunicationComplexity.GapHammingDistanceWanted
