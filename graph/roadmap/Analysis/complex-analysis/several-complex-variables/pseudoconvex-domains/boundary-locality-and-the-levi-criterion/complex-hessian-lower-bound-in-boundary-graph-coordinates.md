# A complex Hessian lower bound in boundary graph coordinates

**Lemma (Lebl, §2.5, proof of Theorem 2.5.8, pp. 96–97, (2.5)–(2.7)).** Let $0\in\partial U$ for a domain $U\subset\mathbb C^n$. Near $0$, suppose $U=\{r<0\}$ for the smooth real graph defining function $r(z)=\varphi(z',\bar z',\operatorname{Re}z_n)-\operatorname{Im}z_n$, where $z'=(z_1,\ldots,z_{n-1})$ and $\varphi$ has zero value and zero first differential at the origin. For $q$ in the coordinate neighborhood and $u,v,c\in\mathbb C^n$, write $\partial r_q(c)=\sum_{k=1}^n r_{z_k}(q)c_k$ and $H_q(u,v)=\sum_{j,k=1}^n\overline{u_j}r_{\bar z_j z_k}(q)v_k$. Assume $H_q(c,c)\ge 0$ for all $c\in\ker\partial r_q$ at every nearby boundary point $q$. After shrinking the neighborhood of $0$, any uniform operator-norm bound $M\ge 0$ for the matrices $(r_{\bar z_j z_k}(q))_{j,k=1}^n$ there gives, for every interior $q$ in that neighborhood and every $c\in\mathbb C^n$,

$$H_q(c,c)\ge -9M\|c\|\,|\partial r_q(c)|.$$

Here $\|\cdot\|$ is the Euclidean norm on $\mathbb C^n$; the matrix operator norm is induced by it. A finite uniform bound exists by continuity on a sufficiently small closed ball.

## Depends on

- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)
- [Complex Hessian](../../complex-hessian/complex-hessian.md): transpose its holomorphic-row matrix to use the barred-row convention above.
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Tangential Levi semipositivity transfers to interior points in boundary graph coordinates](tangential-levi-semipositivity-transfers-to-interior.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Proof

Fix an interior point $q$ near $0$. The coefficient vector representing $\partial r_q$ in the Hermitian inner product, conjugate-linear in its first argument, is $d_q=(\overline{r_{z_1}(q)},\ldots,\overline{r_{z_n}(q)})$. Its norm at $0$ is $1/2$ by the graph normalization, so $\|d_q\|\ge 1/3$ after shrinking the neighborhood. Write $c=a+b$ orthogonally with $a\in\ker\partial r_q$ and $b$ in the span of $d_q$. Equality in Cauchy–Schwarz gives $|\partial r_q(c)|=\|d_q\|\|b\|$, so $\|b\|\le 3|\partial r_q(c)|$, as in (2.6).

The vertical-translation lemma gives $H_q(a,a)\ge 0$. Expanding as in (2.7) yields

$$H_q(c,c)=H_q(a,a)+H_q(b,c)+H_q(c,b)-H_q(b,b).$$

Taking real parts and using the operator-norm bound gives $H_q(c,c)\ge -2M\|b\|\|c\|-M\|b\|^2$. Since $\|b\|\le\|c\|$, this is at least $-3M\|b\|\|c\|$. Substituting the bound on $\|b\|$ proves the claim.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=96), version 4.5 (December 9, 2026), §2.5, proof of Theorem 2.5.8, pp. 96–97, (2.5)–(2.7) and the estimate immediately after (2.7).
