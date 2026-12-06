/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.PCP.TwoProverGame

@[expose] public section

namespace Cslib.TwoProverOneRoundGameWanted

open Cslib.Complexity.PCP
open Cslib.Crypto.Framework (winProb)

/-- **Two-prover one-round game and its value.** A game on finite question types `X`, `Y`
and finite answer types `A`, `B` has a joint question distribution `G.questionLaw` and a
Boolean acceptance predicate `G.accept`. Alice and Bob use local functions `X → A` and
`Y → B`; their success probability is the probability that the predicate accepts under
the joint question law. The classical value is the attained maximum of these probabilities.
Allowing a distribution on pairs of local functions, sampled independently of the questions,
has the same attained maximum. The answer types are assumed nonempty so strategies exist
and the maximum is defined; the two questions may be correlated.

Sources: T. Holenstein, "Parallel Repetition: Simplifications and the No-Signaling Case",
Theory of Computing 5 (2009), 141–172; R. Raz, "A Parallel Repetition Theorem",
SIAM Journal on Computing 27(3) (1998), 763–803. -/
public theorem_wanted two_prover_one_round_game_value {X Y A B : Type*}
    [Finite X] [Finite Y] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (G : TwoProverGame X Y A B) :
    IsGreatest (Set.range G.successProb) G.value ∧
      IsGreatest (Set.range fun ρ : PMF ((X → A) × (Y → B)) =>
        winProb (ρ.bind fun σ =>
          G.questionLaw.map fun q => G.accept q.1 q.2 (σ.1 q.1) (σ.2 q.2))) G.value

end Cslib.TwoProverOneRoundGameWanted
