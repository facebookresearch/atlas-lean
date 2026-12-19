# Tangential Levi semipositivity transfers to interior points in boundary graph coordinates

**Lemma (Lebl, §2.5, proof of Theorem 2.5.8, p. 96, (2.5) and the following paragraph).** Let $U\subset\mathbb C^n$ have smooth boundary through $0$. In boundary graph coordinates, write $z'=(z_1,\ldots,z_{n-1})$ and let $r(z)=\varphi(z',\bar z',\operatorname{Re}z_n)-\operatorname{Im}z_n$ be the smooth real defining function with $U=\{r<0\}$ locally. For $q$ in the coordinate neighborhood and $c\in\mathbb C^n$, write $\partial r_q(c)=\sum_{k=1}^n r_{z_k}(q)c_k$ and $H_q(c,c)=\sum_{j,k=1}^n\overline{c_j}r_{\bar z_j z_k}(q)c_k$. Suppose $H_q(c,c)\ge 0$ whenever $q$ is a nearby boundary point and $\partial r_q(c)=0$. Then the same implication holds at every $q\in U$ sufficiently near $0$.

## Depends on

- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)
- [Complex Hessian](../../complex-hessian/complex-hessian.md): transpose its holomorphic-row matrix to use the barred-row convention above.

## Proof

For an interior point $q=(q',q_n)$ near $0$, set $x=\operatorname{Re}q_n$ and take the boundary point $p=(q',x+i\varphi(q',\bar q',x))$. This point is nearby when $q$ is sufficiently close to $0$. The coordinate $\operatorname{Im}z_n$ enters $r$ only through a linear term, so all first and second derivatives of $r$ are independent of that coordinate. Thus $\partial r_q=\partial r_p$ and $H_q(c,c)=H_p(c,c)$. If $\partial r_q(c)=0$, the boundary hypothesis at $p$ gives $H_q(c,c)\ge 0$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=96), version 4.5 (December 9, 2026), §2.5, proof of Theorem 2.5.8, p. 96, (2.5) and the vertical-translation argument immediately after it.
