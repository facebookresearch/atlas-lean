# Berry: stable functions and dI-domains

Requiring functions to preserve binary meets of compatible elements gives a cartesian closed category finer than the continuous one, in which parallel or is not a morphism.

**Theorem (Berry, 1978).** Let a dI-domain be a consistently complete algebraic cpo satisfying the distributivity axiom (binary meets distribute over compatible binary joins) and the finiteness axiom (every compact element dominates finitely many elements). Call a continuous function $f : D \to E$ stable when for all $x, y \in D$ that are bounded above, $f(x \sqcap y) = f(x) \sqcap f(y)$, and order stable functions by the stable order: $f \le_s g$ when $f(x) = f(y) \sqcap g(x)$ for all $x \sqsubseteq y$. Then dI-domains with stable functions form a cartesian closed category in which the function space is the set of stable functions under the stable order, and the parallel or function is continuous but not stable, so it is not a morphism of this category.

## Expansion

A formalization needs dI-domains with their two axioms, the definition of stability and of the stable order, and the verification that the stable function space is again a dI-domain, which requires computing its compact elements as finite traces (minimal pairs of input and output). Cartesian closure follows once currying and evaluation are shown stable and monotone in the stable order.

The exclusion of parallel or is proved by exhibiting two compatible inputs whose meet is mapped above the meet of the images, which contradicts stability.

Key unstated prerequisites needed before this node is ready for formalization:

- dI-domains with the distributivity and finiteness axioms.
- Stable functions, their traces, and the stable order on the function space.
- Verification of cartesian closure and the explicit counterexample ruling out parallel or.

## Depends on

- [Parallel or is not definable in PCF](../../domain-theoretic-models/parallel-or-is-not-definable-in-pcf.md)

## Proof depends on

- [Parallel or is not definable in PCF](../../domain-theoretic-models/parallel-or-is-not-definable-in-pcf.md)
- [The Scott model of PCF is not fully abstract](../../domain-theoretic-models/the-scott-model-of-pcf-is-not-fully-abstract.md)
- [Conjugation of ω-Scott-continuous maps](../../../../Order/fixed-points-domain-theory/embedding-projection-pairs/arrow-map.md)

## Sources

- G. Berry, Stable models of typed lambda-calculi, Automata, Languages and Programming (ICALP 1978), Lecture Notes in Computer Science 62, Springer, 72–89, [https://doi.org/10.1007/3-540-08860-1_7](https://doi.org/10.1007/3-540-08860-1_7) (main theorems).
