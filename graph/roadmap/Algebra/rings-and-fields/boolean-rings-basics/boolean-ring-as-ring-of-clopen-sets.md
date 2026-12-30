# A Boolean ring as the ring of clopen subsets of its spectrum

Let $B$ be a [Boolean ring](boolean-ring.md); the zero ring is allowed. The subsets of $X=\operatorname{Spec}(B)$ that are both open and closed in the Zariski topology form a Boolean algebra of subsets of $X$, and so [a Boolean ring](ring-from-a-boolean-algebra.md), in which addition is symmetric difference, multiplication is intersection, the zero element is $\varnothing$ and the identity is $X$. The map

$$
b\longmapsto D(b)=\{\mathfrak p\in X:b\notin\mathfrak p\}
$$

is a ring isomorphism from $B$ onto this ring.

## Depends on

- [Boolean ring](boolean-ring.md)
- [Multiplication in a Boolean ring is commutative](commutative-multiplication.md), for the spectrum of $B$ as a commutative ring
- [The ring of a Boolean algebra](ring-from-a-boolean-algebra.md), for intersection and symmetric difference
- [Prime spectrum and residue fields of a ring](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/prime-spectrum-of-a-ring.md), for the Zariski topology and the basic opens
- [Clopen subsets of a topological space](../../../Topology/topological-spaces/clopen-sets/clopen-subsets-of-a-topological-space.md)

## Proof depends on

- [Idempotents and clopen subsets of the prime spectrum](../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotents-and-clopen-subsets.md), for the bijection, as every element of $B$ is idempotent
- [Prime quotients of Boolean rings are two-element fields](quotient-at-a-prime.md), for the addition rule at each prime ideal

## Expansion

First compare the statement with Exercise (13.25) of the cited book and its solution, which gives the isomorphism together with the description by functions.

## Related results

- [Stone representation theorem](../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/stone-representation-theorem.md), for an embedding of a Boolean algebra into a power set. Here the representing space is specified and the map is onto its clopen sets.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (13.25), p. 80, with solution p. 207; see also (1.2), pp. 1–2, for the operations on the clopen sets.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PrimeSpectrum.isIdempotentElemEquivClopens](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L1402 "PrimeSpectrum.isIdempotentElemEquivClopens"), the order isomorphism from the idempotents of any commutative ring with identity to the clopen subsets of its prime spectrum.
