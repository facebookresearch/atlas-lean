# A nonbijective C¹ map with zero entropy and homological growth

There exist a positive integer $q$ with $5\le 2q+3$ and a nonbijective
[map of class $C^1$](ambient-c1-self-map.md) $f:X_q\to X_q$ on the
[sphere product](sphere-product-for-the-entropy-example.md) $X_q=S^1\times(S^2)^{q+1}$
of dimension $2q+3$ with all of the following properties:

- The topological entropy of $f$, measured by uniform dynamical covers of all of $X_q$, is zero.
- The map $f_{*,2}$ induced on real singular homology sends some nonzero
  $w\in H_2(X_q;\mathbb R)$ to $2w$.
- The [homological spectral radius](homological-spectral-radius.md) $\rho(f)$ of $f$,
  taken over all degrees, satisfies $0<\log 2\le\log\rho(f)$.

## Depends on

- [The sphere product for the entropy example](sphere-product-for-the-entropy-example.md)
- [C¹ self-maps by local extension](ambient-c1-self-map.md)
- [Homological spectral radius on the sphere product](homological-spectral-radius.md)
- [Topological entropy of a self-map of a compact space](topological-entropy.md)
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Singular homology functor](../../../Topology/algebraic-topology/homology-cohomology/singular-homology-functor.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Comparison of cover entropy with topological entropy](cover-entropy-eq-topological-entropy.md)

## Expansion

The construction must give one pair $(q,f)$ for all three conclusions. A further
breakdown should isolate the construction, the local extensions and failure of
bijectivity, the zero cover-entropy estimate, and the action on homology,
including the bound for the supremum over all degrees.

## Sources

- ATLAS, [*A noninvertible C¹ map with zero entropy and homological growth, as a statement*](https://github.com/facebookresearch/atlas-lean/commit/8921593030753227e20a368fc267728b461bc88c) (9 December 2026, lines 3–9). The maintainers report three successful checks: Comparator against the challenge with only `propext`, `Quot.sound` and `Classical.choice`, kernel replay of every project module in the proof's closure, and verification by the independent kernel nanoda.
- OpenAI, *math*, revision `3344da59991ed94f9ba711217b29c1d760badfa6`, [`OAI.Problem340.exists_C1_entropy_counterexample`, lines 11–67](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/C1EntropyCounterexample.lean#L11-L67) (not read; unverified), [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/C1EntropyCounterexample.json) (not read; unverified) and [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/151.md) (not read; unverified).
