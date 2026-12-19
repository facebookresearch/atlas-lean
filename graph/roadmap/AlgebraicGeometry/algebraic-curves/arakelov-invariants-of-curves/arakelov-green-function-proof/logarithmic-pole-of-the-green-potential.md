# The logarithmic pole of the Green potential

Let $X$ be a compact connected Riemann surface and $\mu$ a smooth
$(1,1)$-form of integral one. Use the normalized Green potential $g_\mu$
with $d*d[g_\mu(P,\cdot)]=\delta_P-[\mu]$, where $\delta_P$ denotes point
evaluation at $P$. For any point in a holomorphic coordinate chart with
coordinate $z$, there is a neighborhood $U$ of that point in the chart
and a smooth function $h:U\times U\to\mathbb C$ such that for distinct
$P,Q\in U$,

$$
g_\mu(P,Q)=\frac{1}{2\pi}\log|z(Q)-z(P)|+h(P,Q).
$$

## Depends on

- [The conformal Laplacian on functions and currents](conformal-laplacian-on-currents.md)
- [The normalized Green potential of a point](green-potential-of-a-point.md)

## Proof depends on

- [Testing the free-space fundamental solution against a Laplacian](../../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/fundamental-solution-tested-against-a-laplacian.md), in dimension two with the sign reversed for the positive coordinate sum of second derivatives
- [Solving the normalized Poisson equation for a current](normalized-green-current.md), for the equation in the first variable of the integral kernel
- [The normalized Green potential of a point](green-potential-of-a-point.md), for the equation in the second variable
- [Schwartz kernel theorem](../../../../Analysis/distributions/oscillatory-integrals-and-kernels/schwartz-kernel-theorem.md), for identifying distributions on the product by testing against products of test functions
- [Microlocal elliptic regularity](../../../../Analysis/operator-theory/elliptic-pseudodifferential-operators/microlocal-elliptic-regularity.md), for joint smoothness of the remainder under the sum of the two coordinate Laplacians on $U\times U$

## Sources

- P. Bruin, [*Green functions on Riemann surfaces and an application to Arakelov theory*](https://www.math.leidenuniv.nl/~pbruin/scriptie.pdf), Leiden MSc thesis (2006), §2, local expansion between Lemma 2.3 and Proposition 2.4, p. 13.
