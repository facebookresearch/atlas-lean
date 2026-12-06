# Univariate and multivariate cumulants agree

Let $(A,\varphi)$ be a noncommutative probability space and $a\in A$.
Set $m_k=\varphi(a^k)$ for $k\ge 0$. Define $r_n$ for $n\ge 1$ recursively by

$$
r_n=m_n-\sum_{\substack{\pi\in NC(n)\\\pi\ne 1_n}}
             \prod_{V\in\pi}r_{|V|},
$$

where $1_n$ is the one-block partition of $\{1,\ldots,n\}$.
Then the multivariate free cumulants satisfy

$$
\kappa_n(a,\ldots,a)=r_n\qquad(n\ge 1).
$$

## Proof sketch

Specializing the multivariate moment-cumulant formula to equal arguments
gives the same triangular recursion. Every block of a partition different from
$1_n$ has size less than $n$, so induction identifies each lower-order term and
then the order-$n$ term.

## Depends on

- [Noncommutative probability spaces](../free-products-and-probability-spaces/noncommutative-probability-and-moments/noncommutative-probability-space.md)
- [Multivariate free cumulants](multivariate-free-cumulants.md)
- [Free cumulants of a moment sequence](../free-cumulant.md)
- [Noncrossing partitions](../../../../Combinatorics/set-partitions/noncrossing-partitions/noncrossing-partitions-and-the-refinement-order/noncrossing-partition.md)

## Proof depends on

- [Moment-cumulant formula](../moment-eq-sum-noncrossing-prod-free-cumu.md)

## Sources

- Greg Anderson, Alice Guionnet and Ofer Zeitouni, An Introduction to Random Matrices, Cambridge University Press, 2010 (author 2009 numbering) — [checked edition](https://www.math.nyu.edu/~zeitouni/cupbook.pdf), Definition 5.3.13/Lemma 5.3.14, specialized to equal arguments.
