# Splitting prescribed zeros between a boundary product and an entire factor

Let $U\subsetneq\mathbb C$ be open, and list prescribed zeros in $U$, repeating each point according to its finite positive multiplicity. Suppose the distinct points have no accumulation point in $U$. Write $C=\mathbb C\setminus U$ and $d(z)=\inf_{w\in C}|z-w|$. Put a listed point $a$ in the first subsequence if

$$d(a)<\frac{1}{1+|a|},$$

and in the second otherwise. All occurrences of a given point go into the same subsequence.

If the first subsequence $(b_j)$ is infinite, choose $p_j\in C$ nearest to $b_j$. Then $|b_j-p_j|\to0$, and on every nonempty compact $K\subset U$ the rational functions used as arguments of the boundary factors tend uniformly to zero:

$$\sup_{z\in K}\left|\frac{b_j-p_j}{z-p_j}\right|\le\frac{d(b_j)}{\min_{z\in K}d(z)}\longrightarrow0.$$

If the second subsequence is infinite, its moduli tend to infinity. Thus this part of the zero list has no finite accumulation point even in the whole plane, as required for the entire factor in the Weierstrass construction.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=205), v1.10 (November 5, 2026), §8.2.3, proof of Theorem 8.2.7, printed pp. 205–206: the strict distance cutoff on p. 205, then Figure 8.1, the compact-set estimate for the nearest-point factors, and the escaping subsequence on [p. 206](https://www.jirka.org/ca/ca.pdf#page=206).
