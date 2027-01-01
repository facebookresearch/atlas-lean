# A long prime cycle from valuations in a binomial expansion

Let $n$ be a positive integer and $p$ a prime with $n/2<p<n-2$. Let

$$
f(X)=\sum_{j=0}^n a_j X^j,\qquad a_j=\binom nj c_j,
$$

where the $c_j$ are integers with $c_n=1$. Suppose $f$ is separable over $\mathbb Q$, $v_p(c_0)=1$, $p\mid c_j$ for $1\le j\le n-p$, and $p\nmid c_p$.

The lower convex hull of $(j,v_p(a_j))$ for nonzero $a_j$ has an edge from $(0,1)$ to $(p,0)$. For any extension of $v_p$ to the splitting field, exactly $p$ roots have valuation $1/p$. The Galois group over $\mathbb Q$ contains a permutation cycling $p$ roots and fixing the rest.

## Depends on

- For a prime $p$, $v_p$ is the additive valuation on $\mathbb Q$ with $v_p(p)=1$ and $v_p(0)=+\infty$.
- [Galois group of a polynomial](../cubic-and-quartic-galois-groups/galois-group-of-a-polynomial.md)
- The lower Newton polygon uses the coefficient index as horizontal coordinate and the additive valuation as vertical coordinate.

## Proof depends on

- [Valuation of a finite product](../../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/padic-val-rat-finset-prod.md) applied to the factorial formula for binomial coefficients.
- [Root valuations from Newton polygon faces](../../../../../NumberTheory/p-adic-numbers/roots-of-p-adic-polynomials/newton-polygon-root-counts.md) at radius $p^{-1/p}$ with $|x|=p^{-v_p(x)}$.
- For a prime above $p$ of ramification index $e$ in a finite Galois extension of $\mathbb Q$, the extended valuation takes values in $\frac1e\mathbb Z$ on nonzero elements, and the inertia subgroup has order $e$.
- [Cauchy's theorem for finite groups](../../../../../GroupTheory/permutation-groups/symmetric-groups/cauchy-theorem-groups.md)
- [The Galois group acts faithfully on the roots](../../galois-correspondence-and-fixed-fields/faithful-permutation-of-roots.md). A permutation of prime order has only fixed points and cycles of that length.

## Expansion

Check the source for the slope convention. Compare $v_p(a_j)+j/p$ at every index, including $n-p$ and $p$. Distinguish the root count from the existence of an element of order $p$.

## Sources

- Farshid Hajir, *On the Galois group of generalized Laguerre polynomials*, DOI 10.5802/jtnb.505, for the fixed-parameter problem.
