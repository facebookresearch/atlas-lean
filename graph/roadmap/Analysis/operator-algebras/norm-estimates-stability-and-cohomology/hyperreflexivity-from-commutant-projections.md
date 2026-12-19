# Universal hyperreflexivity from commutant projections

Let $H$ be any complex Hilbert space, $M\subseteq\mathcal B(H)$ a unital von Neumann algebra and $T\in\mathcal B(H)$. Put

$$
R=4\sqrt{2},\qquad L=(1+4R)^2,\qquad K=6\pi^2(1+4L),
$$

$$
F=\max\{3K+2,1+2R,2\},\qquad C=3F+2.
$$

Then the operator-norm distance to $M$ satisfies

$$
\inf_{S\in M}\|T-S\|\le 2C\alpha_M(T),
\qquad \alpha_M(T)=\sup_{e\in M',\ e=e^*=e^2}\|(1-e)Te\|.
$$

Here $M'$ denotes the commutant and $1$ the identity on $H$. The bound is independent of the representation and does not require separability.

## Depends on

- [Off-diagonal seminorm of a von Neumann algebra](off-diagonal-seminorm.md)
- [Bounded linear operators and their norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Scalar commutator norm bounded by off-diagonal compressions](scalar-commutator-bound-by-compressions.md)
- [Arveson’s commutant-distance identity](arveson-commutant-distance-identity.md)
- [A fixed constant for all matrix commutator estimates](explicit-matrix-commutator-estimate.md)

## Sources

- [*Kadison’s similarity theorem through uniform derivation estimates*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf), preprint of 23 September 2026, Corollary 1.3, pp. 2–3, (5), (9), (17) and (38), pp. 4, 5, 8 and 25, and §7.5, proof of Corollary 1.3, p. 29.
- [Challenge: constant and exact target](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.lean#L84-L112). The proof is [`universalHyperreflexivity`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/UnconditionalMain.lean#L23-L24) via [`universalHyperreflexivity_of_published`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/ConditionalMain.lean#L90-L95) and [`hyperreflexivity_bound_of_arveson`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/KadisonSimilarity/Hyperreflexivity.lean#L60-L69).
- [Comparator targets and allowed axioms](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/KadisonSimilarity.json#L1-L15); [kernel record for `KadisonSimilarity`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L7789-L7823) ([release and check criteria](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L1-L8)).
- [Earlier statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KadisonSimilarity.lean#L84-L112) and [scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/288.md#L7-L11). For historical context on the [similarity problem](../representations-and-states/similarity-and-representation-problems/kadison-similarity-bounded-unital-homomorphisms.md), see G. Pisier, [*The similarity degree of an operator algebra*](https://arxiv.org/pdf/math/9706211v1#page=4), 1997, introduction, p. 4, discussion of infinite similarity degree.
