# Kolaitis-Panttaja-Tan: complexity of the existence-of-solutions problem in data exchange

Existence of solutions in data exchange is polynomial for a fixed mapping with weakly acyclic target tgds, but both assumptions are needed: some fixed mapping with non-weakly-acyclic target constraints is undecidable, and with the mapping as input the problem is EXPTIME-complete.

**Theorem (Kolaitis, Panttaja and Tan, 2006).** A *schema mapping* consists of a finite set of source-to-target tgds and a finite set of target dependencies (tgds and egds). The *existence-of-solutions problem* asks, given a finite ground source instance $I$, whether there is a finite target instance $J$ such that $(I, J)$ satisfies all dependencies; an egd that would equate two distinct constants rules out a solution. In the *data* version the mapping is fixed; in the *combined* version the mapping (written out explicitly) is part of the input.

1. There is a fixed schema mapping, given by st-tgds and target tgds and egds, for which the data version of the existence-of-solutions problem is undecidable; its target tgds are not weakly acyclic.
2. The combined version, restricted to schema mappings whose target tgds form a weakly acyclic set, is $\mathsf{EXPTIME}$-complete.

In contrast (Fagin, Kolaitis, Miller and Popa), for each fixed mapping with weakly acyclic target tgds the data version is solvable in polynomial time by the chase, which is the base result that both items show cannot be extended.

## Expansion

For item 1 the paper uses universal algebra: target constraints that fail weak acyclicity can force a solution to contain a finite algebra satisfying identities determined by the source instance, and an undecidable problem about finite algebras is reduced to the existence of solutions for one fixed mapping. For item 2, the chase still terminates for weakly acyclic sets, but the number of nulls it introduces may be exponential in the size of the dependencies, which gives membership in $\mathsf{EXPTIME}$ (the chase fails exactly when an egd equates two constants); hardness encodes alternating polynomial-space computations whose configurations are spread over the chase.

Key unstated prerequisites needed before this node is ready for formalization:

- Weak acyclicity and the polynomially bounded chase for a fixed mapping.
- The universal-algebra encoding used for undecidability.
- The exponential bound on the chase when the mapping is part of the input and the matching lower-bound encoding.

## Depends on

- [Weakly acyclic dependencies have polynomially bounded chase](../dependencies-and-the-chase/weakly-acyclic-dependencies-have-polynomially-bounded-chase.md)
- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [The class EXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

- [Weakly acyclic dependencies have polynomially bounded chase](../dependencies-and-the-chase/weakly-acyclic-dependencies-have-polynomially-bounded-chase.md)
- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [The class EXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Sources

- P. G. Kolaitis, J. Panttaja and W.-C. Tan, "The complexity of data exchange", Proceedings of the 25th ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2006), pp. 30–39, [doi:10.1145/1142351.1142357](https://doi.org/10.1145/1142351.1142357) (undecidability under a minimal relaxation of weak acyclicity, EXPTIME-completeness of the combined problem and the restricted classes, stated in the abstract).
