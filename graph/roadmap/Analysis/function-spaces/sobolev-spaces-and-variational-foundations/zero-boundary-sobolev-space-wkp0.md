# W^{k,p}_0(U) and the dual of W^{1,p}_0(U)

For any open set $U \subseteq \mathbb{R}^n$ and $1 \le p < \infty$, the space $W^{k,p}_0(U)$ is the closure of compactly supported smooth test functions in $W^{k,p}(U)$, generalizing $H^1_0(U)$ to arbitrary order $k$ and exponent $p$.

Let $U \subseteq \mathbb{R}^n$ be an open set, let $k \ge 1$ be an integer, and let $1 \le p < \infty$. Define $W^{k,p}_0(U)$ as the closure of $C_c^\infty(U)$ in $W^{k,p}(U)$ with respect to the $W^{k,p}(U)$ norm:

$$
W^{k,p}_0(U) = \overline{C_c^\infty(U)}^{\,W^{k,p}(U)}.
$$

When $k = 1$ and $p = 2$, $W^{1,2}_0(U) = H^1_0(U)$. For $k = 1$ and $1 < p < \infty$ with conjugate exponent $p' = p / (p - 1)$, define the negative-order dual Sobolev space

$$
W^{-1,p'}(U) = \bigl(W^{1,p}_0(U)\bigr)'
$$

equipped with its dual operator norm $\|f\|_{W^{-1,p'}(U)} = \sup \{\langle f, v \rangle : v \in W^{1,p}_0(U),\; \|v\|_{W^{1,p}(U)} \le 1\}$. Every $g \in L^{p'}(U)$ acts continuously on $W^{1,p}_0(U)$ via $\langle g, v \rangle = \int_U g v\,dx$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Test function on an open set](../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Test function on an open set](../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Related topics

- [Minimum-norm representation of a Sobolev functional](../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/coefficient-arrays-for-sobolev-duals/minimum-norm-representation-of-a-sobolev-functional.md): for $1<p<\infty$, represent a member of $W^{-1,p'}(U)$ by an array of $L^{p'}$ coefficients and recover its dual norm by minimizing the array norm.

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.2.2, p. 259.
- [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011](https://doi.org/10.1007/978-0-387-70914-7), Section 9.4, pp. 287–291.
