# A linear lower bound for a regular sequence is undecidable

Fix an integer $k\ge 2$. No algorithm decides, given a $k$-regular sequence $f$ over $\mathbb Z$ promised to take values in $\mathbb N_0$, whether $f\in\Omega(n)$. This asks whether some $c>0$ and $N$ satisfy $f(n)\ge cn$ for **every** $n\ge N$, not just for infinitely many indices.

The input is finite: an integer linear representation, or equivalently a finite system of kernel recurrences with initial values from which every term can be computed. Theorem B states its value-set hypothesis as $\mathbb N\subseteq S\subseteq\mathbb A$, where $\mathbb A$ is the field of real algebraic numbers. The nonnegative integer-valued case above is the one realized by its reduction.

## Depends on

- [Regular integer sequences](is-kregular-sequence.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding Diophantine zeros in a regular sequence](diophantine-digit-count-gap.md)
- [Effective sums and products of regular sequences](pointwise-operations.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Proof outline

Given an integer polynomial $p$, form the sequence $f(n)=(n+1)q_p(n)$ from the digit-count encoding. The factor $n+1$ is regular: reading a digit $d$ from the most significant end updates the represented integer by $x\mapsto kx+d$, a linear update on $(x,1)$. If $p$ has a nonnegative integer root, $f$ is zero at arbitrarily large indices. Otherwise $f(n)\ge n+1$ everywhere. Negating the answer to the linear lower-bound test would therefore decide Hilbert's tenth problem over $\mathbb N_0$.

## Remarks

Equality of two represented regular sequences is decidable (Theorem A). For growth there are separate undecidability results for [power-logarithmic lower bounds](power-log-lower-bounds.md), [boundedness](undecidable-boundedness.md), [power-logarithmic upper bounds](power-log-upper-bounds.md), and [at least polynomial growth](undecidable-polynomial-growth.md).

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §§1.3–1.4, Theorem A and Theorem B with its proof.
