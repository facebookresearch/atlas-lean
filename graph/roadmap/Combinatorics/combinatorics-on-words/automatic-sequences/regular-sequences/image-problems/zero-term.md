# Existence of a zero term is undecidable

Fix an integer $k\ge 2$. Given a finite representation of a $k$-regular sequence $f$ over $\mathbb Z$, it is undecidable whether $f(n)=0$ for some $n\in\mathbb N_0$, including $n=0$.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by a Turing machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding a Diophantine solution as a zero term](diophantine-zero-encoding.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Remarks

At the start of §4, Krenn and Shallit cite Allouche and Shallit, Theorem 5.2, for undecidability of a zero term. They do not give a new proof there. The question is about the existence of one zero, not whether the entire sequence is zero.

## Expansion

An explicit reduction (derived, not stated in the source): evaluate an input integer polynomial on the counts of distinct nonzero digits in a sufficiently large power of base $k$. The resulting $k$-regular sequence has a zero term exactly when the polynomial has a nonnegative integer solution. A test for a zero term would therefore decide Hilbert's tenth problem over $\mathbb N_0$.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v2](https://arxiv.org/abs/2005.09507v2), §4, opening paragraph, citing J.-P. Allouche and J. Shallit, “The ring of $k$-regular sequences,” *Theoretical Computer Science* 98 (1992), 163–197, Theorem 5.2. For the polynomial construction, see Krenn and Shallit, §1.3, Remark 1.1 and §4.2, proof of Theorem J.
