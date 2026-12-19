# The Laplacian of a complex-line slice is four times the restricted Hessian form

**Lemma (explicit slice calculation for Lebl, §2.4, proof of Proposition 2.4.9, p. 85, and Exercise 2.4.2, p. 79).** Let $n\ge 1$, let $U\subseteq\mathbb C^n$ be open, and let $u:U\to\mathbb R$ be twice continuously differentiable in real coordinates. Write $z=(z_1,\ldots,z_n)$ with $z_k=s_k+it_k$ and $s_k,t_k\in\mathbb R$. For $1\le k\le n$, use the Wirtinger operators $\partial_{z_k}=\tfrac12(\partial_{s_k}-i\partial_{t_k})$ and $\partial_{\bar z_k}=\tfrac12(\partial_{s_k}+i\partial_{t_k})$. Define the complex Hessian by $(H_u)_{jk}=\partial_{\bar z_j}\partial_{z_k}u$ for $1\le j,k\le n$, and let $*$ denote conjugate transpose.

For any $a,b\in\mathbb C^n$, regarded as column vectors, define $g(\xi)=u(a+\xi b)$ on the open set $V=\{\xi\in\mathbb C:a+\xi b\in U\}$. For every $\xi=x+iy\in V$ with $x,y\in\mathbb R$, the planar Laplacian $\Delta=\partial_x^2+\partial_y^2$ satisfies

$$
\Delta g(\xi)=4b^*H_u(a+\xi b)b.
$$

**Proof.** Put $F:V\to U$, $F(\xi)=a+\xi b$. Its continuity makes $V$ open, and $g=u\circ F$ is $C^2$. Define $\partial_\xi=\tfrac12(\partial_x-i\partial_y)$ and $\partial_{\bar\xi}=\tfrac12(\partial_x+i\partial_y)$. Expanding their product gives

$$
4\partial_{\bar\xi}\partial_\xi g
=\partial_x^2g-i\partial_x\partial_yg+i\partial_y\partial_xg+\partial_y^2g
=\Delta g,
$$

because the mixed real partial derivatives of $g$ agree.

For each $1\le k\le n$, $F_k=a_k+\xi b_k$ and $\overline{F_k}=\overline{a_k}+\bar\xi\,\overline{b_k}$. Thus $\partial_\xi F_k=b_k$, $\partial_{\bar\xi}F_k=0$, $\partial_\xi\overline{F_k}=0$, and $\partial_{\bar\xi}\overline{F_k}=\overline{b_k}$. The real chain rule written in Wirtinger coordinates therefore gives

$$
\partial_\xi g=\sum_{k=1}^n b_k(\partial_{z_k}u)\circ F.
$$

Applying the same chain rule to each $(\partial_{z_k}u)\circ F$ with $\partial_{\bar\xi}$, the terms involving $\partial_{\bar\xi}F_j$ vanish. Since the $b_k$ are constant, this yields

$$
\partial_{\bar\xi}\partial_\xi g(\xi)
=\sum_{j,k=1}^n\overline{b_j}\,(\partial_{\bar z_j}\partial_{z_k}u)(F(\xi))\,b_k
=b^*H_u(F(\xi))b.
$$

Combining the identities proves the formula, including $b=0$, when both sides vanish.

## Depends on

- [Complex Hessian](../complex-hessian.md)

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.4, Definition 2.4.8, pp. 83–84 (affine slice parametrization); proof of Proposition 2.4.9, p. 85 (reduction to a first-coordinate slice); and Exercise 2.4.2, p. 79 (one-variable Laplacian normalization). The proof above computes the slice identity directly.
