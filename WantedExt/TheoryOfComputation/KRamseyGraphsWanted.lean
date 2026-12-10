/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
public import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound

@[expose] public section

namespace WantedExt.TheoryOfComputation.KRamseyGraphsWanted

/-- **K-Ramsey graphs and bipartite K-Ramsey graphs.** For natural numbers `N` and `K`,
`kRamseyGraph N K false` specifies the type
`{G : SimpleGraph (Fin N) // G.CliqueFree K ∧ Gᶜ.CliqueFree K}`: graphs with neither a clique
nor an independent set on `K` vertices. The value `kRamseyGraph N K true` specifies the type
of bipartite graphs, represented by cross-edge relations `E : Fin N → Fin N → Prop` on two
separate sides, such that every pair of `K`-element subsets `S` and `T` has both an edge and
a nonedge in `S × T`. Each specified type is fixed by equality to its defining subtype;
no inhabitant of either graph type is required. No restriction on `N` or `K` is imposed.

Sources: P. Erdős, "Some remarks on the theory of graphs", *Bulletin of the AMS* 53 (1947);
E. Chattopadhyay and D. Zuckerman, "Explicit two-source extractors and resilient functions",
*Annals of Mathematics* 189(3) (2019), STOC (2016), ECCC TR15-119. -/
public def_wanted kRamseyGraph (N K : ℕ) (bipartite : Bool) :
    {graphType : Type // graphType =
      if bipartite then
        {E : Fin N → Fin N → Prop //
          ∀ S T : Finset (Fin N), S.card = K → T.card = K →
            (∃ s ∈ S, ∃ t ∈ T, E s t) ∧
            (∃ s ∈ S, ∃ t ∈ T, ¬ E s t)}
      else
        {G : SimpleGraph (Fin N) // G.CliqueFree K ∧ Gᶜ.CliqueFree K}}

end WantedExt.TheoryOfComputation.KRamseyGraphsWanted
