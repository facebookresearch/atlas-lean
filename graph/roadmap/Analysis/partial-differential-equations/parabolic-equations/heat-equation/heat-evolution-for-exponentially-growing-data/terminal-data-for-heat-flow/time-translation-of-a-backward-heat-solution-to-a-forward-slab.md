# Time translation of a backward heat solution to a forward slab

**Lemma (Kinnunen, §5.3, p. 151, and §5.5, Remark 5.20(3), pp. 162–163).** Let $n\ge 1$ and let $u:\mathbb R^n\times(-\infty,0]\to\mathbb R$ be bounded and continuous, $C^1$ in time and $C^2$ in space for $t<0$, and satisfy $\partial_t u=\Delta_x u$ there. Here $\Delta_x$ is the sum of the second spatial coordinate derivatives. For any $T>0$, define $v(x,s)=u(x,s-T)$ for $x\in\mathbb R^n$ and $0\le s\le T$. Then $v$ is bounded and continuous on $\mathbb R^n\times[0,T]$, is $C^1$ in time and $C^2$ in space for $0<s<T$, and satisfies $\partial_s v=\Delta_x v$ there. Its initial slice is $v(x,0)=u(x,-T)$ and its terminal slice is $v(x,T)=u(x,0)$.

## Depends on

- [Classical time derivative](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof

Translation preserves continuity, boundedness, and the stated interior regularity. On $0<s<T$ the original time $s-T$ is negative, and its derivative with respect to $s$ is $1$. The spatial variable is unchanged, so

$$
\partial_s v(x,s)=\partial_t u(x,s-T)=\Delta_x u(x,s-T)=\Delta_x v(x,s).
$$

The two slice identities follow by substituting $s=0$ and $s=T$ in the definition of $v$. This shifts the origin of time without reversing its direction.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§5.3, translated homogeneous initial-value problem following (5.4), p. 151](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=154) (time translation of the heat equation).
- Kinnunen, [§5.5, Remark 5.20(3), pp. 162–163](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=165) (negative-time problem and the slices at $-T$ and $0$).
