# Existence of a zero term is undecidable

Fix an integer $k\ge 2$. Given a finite representation of a $k$-regular sequence $f$ over $\mathbb Z$, it is undecidable whether there is some $n\in\mathbb N_0$ with $f(n)=0$. The question includes the initial term $f(0)$; it does not ask whether every term vanishes.

For a polynomial with integer coefficients, evaluate it on the counts of distinct nonzero digits in a sufficiently large power of base $k$. The resulting sequence has a zero exactly when the polynomial has a nonnegative integer solution. A test for a zero term would therefore decide Hilbert’s tenth problem over $\mathbb N_0$.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by a Turing machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding a Diophantine solution as a zero term](diophantine-zero-encoding.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §4, opening paragraph (citing Allouche and Shallit, “The ring of $k$-regular sequences,” Theorem 5.2), and §1.3; see also the polynomial encoding in the proof of Theorem J.
