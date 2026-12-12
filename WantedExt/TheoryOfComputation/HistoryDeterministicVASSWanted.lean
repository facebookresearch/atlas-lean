/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.VASS.HistoryDeterministic

/-!
# History-deterministic VASS recognize more languages than deterministic VASS

In the coverability and in the reachability semantics, some language recognized by a
history-deterministic vector addition system with states is recognized by no deterministic one.
The definitions are in `CSLibExt.Computability.Automata.VASS.Basic` and
`CSLibExt.Computability.Automata.VASS.HistoryDeterministic`.
-/

@[expose] public section

namespace Cslib.Automata.VASS

/-- **HD VASS recognize languages that deterministic VASS cannot.** In each of the coverability and
the reachability semantics, there are a finite alphabet $\Sigma$ and a language $L$ over $\Sigma$
such that $L$ is HD-VASS recognizable in that semantics, while no deterministic VASS recognizes
$L$: for every finite type $Q$ of states, every dimension $k$ and every deterministic $k$-VASS
$\mathcal{A}$ with alphabet $\Sigma$ and states $Q$, the language of $\mathcal{A}$ in that
semantics differs from $L$. History-determinism is that of `VASS.IsHistoryDeterministic`, whose
resolvers return no transition when no transition labelled by the next letter can be taken.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Lemmas 2 and 3 of Section 3.1, the
separations behind Theorem 1, one in each semantics, and Section 1, which announces "examples of
1-dim. HD VASSs for which no equivalent deterministic ones exist in any dimension k", with the
numbering of that version. -/
public theorem_wanted exists_isHDRecognizable_forall_isDeterministic_language_ne
    (sem : Semantics) :
    ∃ (Symbol : Type) (_ : Finite Symbol) (L : Language Symbol), IsHDRecognizable sem L ∧
      ∀ (State : Type*) [Finite State] (k : ℕ) (A : VASS Symbol State k),
        A.IsDeterministic → A.language sem ≠ L

end Cslib.Automata.VASS
