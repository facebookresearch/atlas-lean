# The Laplacian along an affine complex line is four times the complex Hessian quadratic form

**Lemma (Lebl, §2.4, Proposition 2.4.9, p. 85, and Exercise 2.4.2, p. 79).** Let $U\subseteq\mathbb C^n$ be open and let $u:U\to\mathbb R$ be $C^2$ in real coordinates. For $a,b\in\mathbb C^n$ with $b\ne 0$, set $V=\{\xi\in\mathbb C:a+b\xi\in U\}$ and $g(\xi)=u(a+b\xi)$ on $V$. Write $H_u(z)$ for the complex Hessian with $(j,k)$ entry $\partial^2u/\partial\bar z_j\,\partial z_k$ at $z$. Then for each $\xi\in V$,

$$\Delta g(\xi)=4b^*H_u(a+b\xi)b,$$

where $b^*$ is the conjugate transpose of the column vector $b$ and $\Delta=\partial_x^2+\partial_y^2$ for $\xi=x+iy$.

Choose an invertible complex matrix $A$ with first column $b$, and set $F(w)=u(a+Aw)$ wherever $a+Aw\in U$. Under this affine change of coordinates the Hessian is $H_F(w)=A^*H_u(a+Aw)A$, as in Proposition 2.4.9. On the first coordinate axis, $g(\xi)=F(\xi,0,\ldots,0)$. Exercise 2.4.2 identifies $\Delta g(\xi)/4$ with the first diagonal entry of $H_F$ at $(\xi,0,\ldots,0)$. Since the first column of $A$ is $b$, that entry is $b^*H_u(a+b\xi)b$.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Complex Hessian](../complex-hessian.md)

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.4, proof of Proposition 2.4.9, p. 85 (congruence and affine reduction to the first coordinate axis), and Exercise 2.4.2, p. 79 (planar Laplacian identity).
