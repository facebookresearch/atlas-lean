# Undecidability of a zero term

Fix an integer $k\ge2$. There is no algorithm that, given a finite representation of a $k$-regular sequence $f$ over $\mathbb Z$, decides whether $f(n)=0$ for some $n\ge0$. The input may be an integer linear representation, or a finite system of kernel identities and initial values determining the sequence: the two presentations are effectively interconvertible.

## Reduction

Hilbert’s tenth problem asks whether an integer polynomial has a zero in nonnegative integers. From such a polynomial, sequence (4.1) in the proof of Theorem H gives a $k$-regular sequence with a zero term exactly when the polynomial has a solution. A decision procedure for a zero term would therefore decide Hilbert’s tenth problem.

## Depends on

- [$k$-regular sequence](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding a polynomial zero by digit counts](digit-count-encoding.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, [*Decidability and $k$-regular sequences*](https://doi.org/10.1016/j.tcs.2022.01.018), *Theoretical Computer Science* 907 (2022), 34–44; [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §§1.3–1.4, opening of §4 (zero-term problem), and §4.1, proof of Theorem H, (4.1).
- Krenn and Shallit credit the zero-term theorem to Jean-Paul Allouche and Jeffrey Shallit, *The ring of $k$-regular sequences*, *Theoretical Computer Science* 98 (1992), 163–197, Theorem 5.2.
