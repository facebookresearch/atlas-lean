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

namespace MathlibExt.Computability.CommunicationComplexity.GapHammingWanted

/-- **Public-coin protocol solving a promise problem.** A public-coin protocol has error at most
`ε` on the defined inputs of a partial Boolean function. Inputs with value `none` impose no
requirement. -/
def publicCoinSolvesPromise {X Y R : Type*} [Fintype R] [Nonempty R]
    (P : PublicCoinProtocol X Y R) (f : X → Y → Option Bool) (ε : ℝ) : Prop :=
  ∀ x y b, f x y = some b → (P.errorProb (fun _ _ => b) x y : ℝ) ≤ ε

/-- **Randomized communication complexity of a promise problem.** The promise version of
`randComplexity`: the least randomized protocol cost
with error at most `ε` on defined inputs. Like `randComplexity`, this uses
`sInf ∅ = 0` when no protocol meets the error bound. -/
noncomputable def promiseRandComplexity {X Y : Type*}
    (f : X → Y → Option Bool) (ε : ℝ) : ℕ :=
  sInf {c | ∃ P : RandomizedProtocol X Y, P.cost ≤ c ∧
    ∀ x y b, f x y = some b → P.error (fun _ _ => b) x y ≤ ε}

/-- **Gap-Hamming Distance promise problem `GHD_{n,g}`.** Alice and Bob hold
`x, y : Fin n → Bool`. The answer is `true` exactly when
`hammingDist x y ≥ n/2 + g`, and `false` exactly when
`hammingDist x y ≤ n/2 - g`; it is undefined between these thresholds.
Threshold arithmetic is over `ℝ`. The positive gap excludes overlapping
answer regions. Randomized error is required only on defined inputs, as in
`publicCoinSolvesPromise` and `promiseRandComplexity`, rather than on a total
extension via `randComplexity`. The conditions `n ≥ 1` and `g ≤ n/2` of the usual setting are not
assumed: the definition takes any `n` and any `g > 0`, and so generalizes that setting.

Sources: P. Indyk and D. Woodruff, "Tight lower bounds for the distinct
elements problem", FOCS (2003), 283–288, doi:10.1109/SFCS.2003.1238202;
A. Chakrabarti and O. Regev, "An optimal lower bound on the communication
complexity of Gap-Hamming-Distance", SIAM J. Comput. 41(5) (2012), 1299–1317,
doi:10.1137/120861072. -/
def_wanted gapHamming (n : ℕ) (g : ℝ) (hg : 0 < g) :
  {f : (Fin n → Bool) → (Fin n → Bool) → Option Bool //
    ∀ x y,
      (f x y = some true ↔ (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ)) ∧
      (f x y = some false ↔ (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g)}

end MathlibExt.Computability.CommunicationComplexity.GapHammingWanted
