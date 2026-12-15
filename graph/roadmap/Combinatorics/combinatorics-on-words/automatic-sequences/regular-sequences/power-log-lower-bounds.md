# Power-logarithmic lower bounds for regular sequences are undecidable

Fix an integer $k\ge 2$, a real number $\sigma$, and a nonnegative integer $\ell$, with $(\sigma,\ell)\ne(0,0)$. Suppose $k^\sigma$ is algebraic. Let $S$ be a subring of the real algebraic numbers that contains $\mathbb Z$ and $k^\sigma$. No algorithm decides, given a $k$-regular sequence $f$ over $S$ by a finite representation, whether there exist $c>0$ and $N\ge 2$ such that

$$
f(n)\ge c\,n^\sigma(\log n)^\ell\qquad\text{for every }n\ge N.
$$

## Depends on

- [Regular sequences over a ring](k-regular-sequences-over-a-ring.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding Diophantine zeros in a regular sequence](diophantine-digit-count-gap.md)
- [A Jordan block realizes power-logarithmic growth](jordan-growth-scale.md)
- [Effective sums and products of regular sequences](pointwise-operations.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Proof outline

Given $p$, multiply its digit-count sequence $q_p$ by $h+1$, where $h$ is the nonnegative Jordan-block sequence of order $n^\sigma(\log n)^\ell$. A root of $p$ gives arbitrarily late zeros of the product, ruling out the lower bound. Without a root, $q_p\ge 1$ everywhere, so the product is at least $h$ and satisfies the bound. Deciding which occurs would decide whether $p$ has a nonnegative integer zero.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), Corollary C and its proof, using Remark 3.1.
