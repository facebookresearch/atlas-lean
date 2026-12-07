# P is contained in BPP

Every decision problem decidable in deterministic polynomial time belongs to BPP: $\mathsf{P} \subseteq \mathsf{BPP}$.

## Proof sketch

A deterministic polynomial-time decider, used as a verifier that ignores its random string, accepts every member with probability $1$ and every non-member with probability $0$.

## Depends on

- [The complexity class P](../../../structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/p.md)
- [BPP](../../../structural-complexity/time-and-space-classes/time-and-space-complexity-classes/part-01/bpp.md)

## Proof depends on

- [The complexity class P](../../../structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/p.md)
- [BPP](../../../structural-complexity/time-and-space-classes/time-and-space-complexity-classes/part-01/bpp.md)
- [Polynomial-time computable functions](../../../structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Polynomial-time functions are closed under composition](../../../models-of-computation-and-computability/turing-machines/composition-of-multi-stack-machines/comp-2.md)

## Expansion

This page becomes ready once:

- The projection of a pair of bitstrings to its first component is polynomial-time computable, so that composing it with the deterministic decider gives a verifier that ignores its random string (proof prerequisite; not yet stated)

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, web draft of 2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Section 7.8 ("We know that P ⊆ BPP ⊆ P/poly").
