/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.PCP.FGLSSGraph

@[expose] public section

namespace Cslib.FGLSSGraphWanted

open Cslib.Complexity.PCP

/-- **FGLSS conflict graph of a nonadaptive PCP verifier.** At input `x`, with `r` random
bits, the vertices are exactly the accepting `FGLSSView`s. Each view assigns one Boolean
answer to every distinct queried position; the verifier receives these answers in query-list
order, including repetitions. Two distinct vertices are adjacent exactly when their answers
disagree at a position queried by both. In particular, distinct vertices with equal random
strings are adjacent.

The query and decision maps use the representation of `Cslib.Complexity.Classes.PCP`.
The construction is stated for arbitrary such maps: completeness, soundness, and running-time
bounds are unnecessary for this local graph definition. Query lists and random strings are
finite, so the accepting vertex type is finite, including when no views are accepted.

Sources: U. Feige, S. Goldwasser, L. Lovász, S. Safra and M. Szegedy, "Interactive Proofs
and the Hardness of Approximating Cliques", Journal of the ACM 43(2) (1996), 268–292,
Definitions 3.2–3.4, using conflict adjacency; O. Goldreich, "Computational Complexity:
A Conceptual Perspective", Cambridge University Press (2008). -/
public def_wanted fglssGraph (queries : List Bool × List Bool → List ℕ)
    (accepts : List Bool × List Bool × List Bool → Bool) (x : List Bool) (r : ℕ) :
    {G : SimpleGraph (FGLSSView queries accepts x r) //
      (∀ v w : FGLSSView queries accepts x r,
        G.Adj v w ↔ v ≠ w ∧
          ∃ (p : ℕ) (hv : p ∈ queries (x, List.ofFn v.coins))
            (hw : p ∈ queries (x, List.ofFn w.coins)),
            v.answer ⟨p, List.mem_toFinset.mpr hv⟩ ≠
              w.answer ⟨p, List.mem_toFinset.mpr hw⟩) ∧
      (∀ v w : FGLSSView queries accepts x r,
        v.coins = w.coins → v ≠ w → G.Adj v w)}

end Cslib.FGLSSGraphWanted
