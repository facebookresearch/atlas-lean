# Equality of the image with the integers is undecidable

Fix an integer $k\ge 2$ and a set of allowed term values $S\supseteq\mathbb Z$. Given a finitely represented $k$-regular sequence $f$ over $S$, it is undecidable whether

$$
\{f(n):n\in\mathbb N_0\}=\mathbb Z.
$$

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by a Turing machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding a Diophantine solution as a zero term](diophantine-zero-encoding.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Remarks

Krenn and Shallit's proof (§4.2, Theorem J), paraphrased: let $h(m)$ be the value of an integer polynomial $p$ on the counts of digits $1,\ldots,t$ in the expansion of $m$ in a power of base $k$. Use the polynomial itself, not its square, in the third part of the shuffle:

$$
f(3m)=m+1,\qquad f(3m+1)=-m-1,\qquad f(3m+2)=h(m).
$$

Then $\{f(n):n\in\mathbb N_0\}=\mathbb Z$ if and only if there exist nonnegative integers $x_1,\ldots,x_t$ with $p(x_1,\ldots,x_t)=0$.

## Expansion

Reading the three residue classes (derived, not stated in the source): choose $K=k^r>t$ with $r\ge 1$ so that all $t$ digits exist (the source writes $K\ge t$). The first residue class $n=3m$ yields precisely the positive integers and the second $n=3m+1$ yields precisely the negative integers, so neither produces zero; hence $0$ enters the image solely through the third class $f(3m+2)=h(m)$. The construction uses only integer matrices and vectors.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v2](https://arxiv.org/abs/2005.09507v2), §4.2, Theorem J and its proof; §1.3 and §1.5(d).
