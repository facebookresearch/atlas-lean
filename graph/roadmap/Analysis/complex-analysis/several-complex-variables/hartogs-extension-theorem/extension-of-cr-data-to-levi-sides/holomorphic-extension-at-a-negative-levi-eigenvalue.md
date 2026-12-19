# Holomorphic extension at a boundary point with a negative Levi eigenvalue

**Theorem (Lebl, Theorem 2.3.11).** Let $n\ge 2$ be an integer and let $U\subseteq\mathbb C^n$ be open with smooth boundary near $p\in\partial U$. Let $W$ be an open neighborhood of $p$ and let $r:W\to\mathbb R$ be a smooth local defining function: $U\cap W=\{z\in W:r(z)<0\}$, $\partial U\cap W=\{z\in W:r(z)=0\}$, and $dr$ is nonzero on $\partial U\cap W$. In the standard complex coordinates $z_1,\ldots,z_n$, the complex tangent space at $p$ is

$$
T_p^{\mathbb C}(\partial U)=\left\{v\in\mathbb C^n:\sum_{k=1}^n\frac{\partial r}{\partial z_k}(p)v_k=0\right\}.
$$

Suppose the Levi form has a negative direction: there is a vector $v\in T_p^{\mathbb C}(\partial U)$ for which

$$
\sum_{j,k=1}^n \frac{\partial^2r}{\partial z_j\,\partial\bar z_k}(p)v_j\bar v_k<0.
$$

Then there is an open neighborhood $V$ of $p$ such that every holomorphic function $g:U\to\mathbb C$ agrees on $U\cap V$ with a holomorphic function on $V$.

## Depends on

- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)
- [Complex Hessian](../../complex-hessian/complex-hessian.md): the Levi form is the Hermitian quadratic form of the complex Hessian of $r$ at $p$ restricted to the complex tangent space defined above.

## Expansion

Separate the local biholomorphic quadratic normal form for the boundary (Lemma 2.3.9) and holomorphic extension from a Hartogs figure to its polydisc hull into proof prerequisites. In the construction on p. 76, track how the negative quadratic term places the figure inside $U$ while its hull contains $p$. Use the identity theorem on the component of the hull's overlap with $U$ that connects the figure to the one-sided neighborhood of $p$, so the resulting extension agrees with $g$ on $U\cap V$ after shrinking $V$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.3, Theorem 2.3.11, p. 75 (statement) and p. 76 (Hartogs figure construction).
