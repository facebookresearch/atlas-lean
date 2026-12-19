# Boundary distance is the infimum of the directional disc radii

**Lemma (Lebl, §2.5, proof of Theorem 2.5.6(iv) ⇒ (i), pp. 92–93).** Let $U\subsetneq\mathbb C^n$ be a domain and $z\in U$. Write $\rho(z)=\operatorname{dist}(z,\partial U)$ for the Euclidean boundary distance and $\rho_c(z)$ for the directional disc radius at $z$ for each Euclidean unit vector $c$. Then

$$
\rho(z)=\inf_{\|c\|=1}\rho_c(z),\qquad -\log\rho(z)=\sup_{\|c\|=1}\bigl(-\log\rho_c(z)\bigr),
$$

where $-\log(+\infty)=-\infty$.

## Proof

The open ball of radius $r$ about $z$ is the union of the open affine discs of radius $r$ in all unit directions. Thus every $0<r<\inf_{\|c\|=1}\rho_c(z)$ gives a ball contained in $U$, while any ball contained in $U$ has radius at most each $\rho_c(z)$. The largest such open ball has radius $\rho(z)$, which gives the first identity. The second follows because $-\log$ is continuous and decreasing on the positive reals and tends to $-\infty$ at infinity.

## Depends on

- [Directional disc radius](directional-disc-radius.md)
- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Real logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*, v4.5, §2.5, proof of Theorem 2.5.6(iv) ⇒ (i), p. 92 and Figure 2.15 on p. 93](https://www.jirka.org/scv/scv.pdf#page=92).
