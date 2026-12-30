# The distributions $\delta_a,D\delta_a,\ldots,D^{n-1}\delta_a$ on $\mathbb R$ are linearly independent

Let $a\in\mathbb R$ and $n\ge1$. On the smooth compactly supported complex-valued test functions on $\mathbb R$, write $\delta_a(\varphi)=\varphi(a)$ and $(DT)(\varphi)=-T(\varphi')$, so that $(D^k\delta_a)(\varphi)=(-1)^k\varphi^{(k)}(a)$. If $c_0,\dots,c_{n-1}\in\mathbb C$ and $\sum_{k=0}^{n-1}c_kD^k\delta_a=0$, then $c_0=\dots=c_{n-1}=0$. More precisely, if $\chi$ is a test function equal to $1$ near $a$ and $\varphi_j(x)=(x-a)^j\chi(x)$, then

$$\Bigl(\sum_{k=0}^{n-1}c_kD^k\delta_a\Bigr)(\varphi_j)=(-1)^j\,j!\,c_j\qquad(0\le j\le n-1).$$

## Depends on

- [Delta distribution](../tempered-distributions/definitions-and-examples/delta-distribution.md): evaluation at $a$, restricted to compactly supported smooth tests.
- [Distribution Derivative](../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/distribution-derivative.md): the derivative of a complex distribution as the negative transpose.

## Proof depends on

- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md): a partition of unity on a compact neighbourhood.
- The $k$-th derivative of $(x-a)^j$ at $a$ is $j!$ for $k=j$ and zero otherwise (plain text).

## Related topics

- [A distribution supported at one point is a finite sum of Dirac derivatives](../oscillatory-integrals-and-kernels/a-distribution-supported-at-one-point-is-a-finite-delta-sum.md)

## Expansion

- Formalize the linear independence of the derivatives of a Dirac mass.

## Sources

- The result is derived here.
