# Ehrhard: hypercoherences and strongly stable functions

Strengthening coherence from pairs to arbitrary finite sets yields strongly stable functions, a cartesian closed model that computes the extensional collapse of the sequential algorithms model at first order.

**Theorem (Ehrhard, 1993).** A hypercoherence consists of a set of tokens together with a set of finite nonempty coherent subsets containing all singletons, and a function between hypercoherences is strongly stable when it is continuous and maps every finite compatible (coherent) family of states to a family whose image has the expected greatest lower bound, preserving finite coherent meets. Then hypercoherences with strongly stable functions form a cartesian closed category which also models linear logic, with the exponential given by the finite coherent subsets, and at first-order types this category computes the extensional collapse of the model of sequential algorithms: a first-order function is strongly stable exactly when it is the extensional collapse of a sequential algorithm.

## Expansion

A formalization needs hypercoherences, their states, the notion of coherent family, and strong stability with the preservation condition stated in terms of greatest lower bounds of such families. Cartesian closure requires constructing the function space as a hypercoherence whose tokens are pairs of a finite coherent set of inputs and an output token.

The extensional collapse statement requires the sequential algorithms model, the collapse relation, and a two-way argument: every sequential algorithm collapses to a strongly stable function, and every strongly stable function at first order is such a collapse.

Key unstated prerequisites needed before this node is ready for formalization:

- Hypercoherences, their states, coherent families, and the strongly stable condition.
- The exponential and function space constructions making the category cartesian closed.
- The extensional collapse relation to sequential algorithms and the first-order correspondence.

## Depends on

- [Parallel or is not definable in PCF](../../domain-theoretic-models/parallel-or-is-not-definable-in-pcf.md)

## Proof depends on

- [Parallel or is not definable in PCF](../../domain-theoretic-models/parallel-or-is-not-definable-in-pcf.md)
- [The Scott model of PCF is not fully abstract](../../domain-theoretic-models/the-scott-model-of-pcf-is-not-fully-abstract.md)
- [Girard's translation](../../../../Logic/proof-theory/girard-s-translation-into-linear-logic/translate.md)

## Sources

- T. Ehrhard, Hypercoherences: a strongly stable model of linear logic, Mathematical Structures in Computer Science 3(4) (1993), 365–385, [https://doi.org/10.1017/s0960129500000281](https://doi.org/10.1017/s0960129500000281) (main theorems).
