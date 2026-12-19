# A holomorphic product for zeros near the boundary

**Lemma (from the proof of Lebl, §8.2.3, Theorem 8.2.7, pp. 205–206).** Let $U\subsetneq\mathbb C$ be open and put $F=\mathbb C\setminus U$. Let $(c_k)$ be an infinite sequence of distinct points in $U$ with no limit point in $U$, and let $m_k$ be a positive integer for each $k$. Suppose $d(c_k,F)<1/(|c_k|+1)$ for every $k$, where $d(z,F)=\inf_{p\in F}|z-p|$. List each $c_k$ exactly $m_k$ times in a sequence $(a_n)_{n\ge1}$, and choose $p_n\in F$ with $|a_n-p_n|=d(a_n,F)$. With $E_n$ the [elementary factor](elementary-factor.md) of index $n$, the product

$$
G(z)=\prod_{n=1}^{\infty}E_n\!\left(\frac{a_n-p_n}{z-p_n}\right)
$$

converges uniformly absolutely on every compact subset of $U$. Its limit is holomorphic on $U$ and has exactly the zeros $c_k$, each of order $m_k$.

## Proof

The distance split gives $|a_n-p_n|\to0$. On a nonempty compact set $K\subset U$, the denominators $|z-p_n|$ are bounded below by the positive number $\inf_{z\in K}d(z,F)$. Thus the arguments of the elementary factors eventually have modulus at most $1/2$, uniformly on $K$. The deviations of those factors from $1$ are bounded by $2^{-n-1}$, giving the required compact-uniform absolute convergence.

The factor of index $n$ has a simple zero at $a_n$ and no other zeros in $U$: its linear part satisfies $1-(a_n-p_n)/(z-p_n)=(z-a_n)/(z-p_n)$, and its exponential part never vanishes. At $c_k$, separate the $m_k$ factors that vanish there. The convergence and zero criterion gives a holomorphic remaining product that is nonzero at $c_k$, so the order is exactly $m_k$. The same criterion rules out zeros away from the listed points.

## Depends on

- [Elementary factors for products with prescribed zeros](elementary-factor.md)
- [Multiplicity of a root of $f = w$](../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md)

## Proof depends on

- [Splitting a zero list by distance to the complement](splitting-a-zero-list-by-distance-to-the-complement.md)
- [Disc estimate for the deviations of elementary factors from one](unit-disc-factor-estimate.md)
- [Compact-uniform absolute convergence of a product of holomorphic functions](holomorphic-product-and-zeros.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §8.2.3, proof of Theorem 8.2.7, pp. 205–206: the repeated zero list, the nearest points in Figure 8.1, and the estimate and product on p. 206.
