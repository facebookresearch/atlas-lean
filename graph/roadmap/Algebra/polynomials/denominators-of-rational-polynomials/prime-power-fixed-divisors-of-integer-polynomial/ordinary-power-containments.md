# Ordinary ideal powers always give a lower bound

Let $p$ be a positive prime and $n\geq 1$ an integer. Work in $R=\mathbb Z[X]$, with all ideal powers taken in $R$. For each integer $r\geq 1$, let $I_{p^r}$ be the ideal of polynomials $f\in R$ such that $p^r$ divides $f(a)$ for every $a\in\mathbb Z$; write $I_p$ for the case $r=1$. For each integer $j$ with $0\leq j<p$, set $M_j=(p,X-j)$ and

$$
Q_{n,j}=\bigcap_{\substack{i\in\mathbb Z,\ 0\leq i<p^n\\ i\equiv j\pmod p}}(p^n,X-i).
$$

Then $M_j^n\subseteq Q_{n,j}$ for every such $j$. Consequently, with $P_p(X)=\prod_{j=0}^{p-1}(X-j)$, one has

$$
I_p^n=(p,P_p(X))^n\subseteq I_{p^n}.
$$

Neither reverse inclusion is asserted for arbitrary $n$.

## Depends on

- [Integer polynomials with all values divisible by a prime power](prime-power-value-ideal.md)
- [Grouping the evaluation ideals according to their radical](grouped-classes.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [Ordinary powers inside a single evaluation ideal](ordinary-power-single-lift.md)
- [Product and intersection of ordinary residue-class ideal powers](ordinary-power-factorization.md)
- [The primary decomposition of the fixed-divisor ideal](primary-decomposition.md)
- [Generators of the fixed-divisor ideal at the first power](first-power.md)

## Proof

For each $i$ in the intersection defining $Q_{n,j}$, the single-lift inclusion gives $M_j^n\subseteq(p^n,X-i)$. Intersecting over those $i$ proves the local bound. Now intersect over $j$ and use the two decompositions to obtain

$$
I_p^n=\bigcap_{j=0}^{p-1}M_j^n\subseteq\bigcap_{j=0}^{p-1}Q_{n,j}=I_{p^n}.
$$

The first-power formula $I_p=(p,P_p(X))$ gives the displayed generators for the ideal being raised to the $n$-th power.

## Sources

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/html/1304.7450v3), *Journal of Algebra* 398 (2014), 227–242. See arXiv:1304.7450v3, §3, Remark 2 and equation (4), p. 10, and Lemma 3.2 and Corollary 3.1 with proof, p. 11.
