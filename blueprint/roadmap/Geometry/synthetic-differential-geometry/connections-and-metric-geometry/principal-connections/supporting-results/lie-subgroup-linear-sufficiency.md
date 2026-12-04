# First-monad containment implies equality of a connected Lie group and subgroup

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

Assume the open-image principle. Let $G$ be connected in the chosen topology,
and let $H$ be a Lie subgroup with compatible first monads.
If $M_1^G(1)\subseteq H$, then $H=G$.
The monad compatibility makes the inclusion a submersion at the unit;
translations make it a submersion everywhere, its image is open, and the
open-subgroup theorem finishes the argument.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Lie subgroups with compatible first monads](../definitions/lie-subgroup-monad-compatibility.md) — `af_32c4a8382d0ff67d25bb47dc`
- [Submersions of first monads](../definitions/first-monad-submersion.md) — `af_1365fe5e5eb076a1b11ebd5b`
- [The open-image principle for submersions](../definitions/open-image-principle.md) — `af_b9992dd98559b0615b389b32`
- [Connectedness for a chosen openness notion](../../distributions-and-the-frobenius-theorem/definitions/connectedness-for-chosen-opens.md) — `af_e90701aa35fe9211be19a34d`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [An open subgroup of a connected group is the whole group](open-subgroup-connected-group.md) — `af_3c17429530f1ccdd99dbdf11`
- [Properties of the neighbour relations of a manifold](../../../synthetic-differential-topology/open-inclusions-and-manifolds/properties-of-the-neighbour-relations.md) — `af_d7311b28209864b1df79d097`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §9.6, Proposition 9.6.6 and Corollary 9.6.7, topological-connectedness
  proof. [Author draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the
  August 2009 author draft; numbering to verify against print.
