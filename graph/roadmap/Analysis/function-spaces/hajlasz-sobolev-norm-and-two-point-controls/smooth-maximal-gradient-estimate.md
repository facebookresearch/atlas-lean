# Maximal-gradient estimate for continuously differentiable functions

For each integer $n\ge 1$ there is a finite constant $C_n>0$ with the following property. If $u:\mathbb R^n\to\mathbb R$ is continuously differentiable and $Du=(\partial_1u,\ldots,\partial_nu)$ is its classical gradient, set

$$
m_u(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|Du(z)|\,dz,
$$

where $B(x,r)=\{z\in\mathbb R^n:|z-x|<r\}$, lengths are Euclidean, and $|B(x,r)|$ is Lebesgue volume. The supremum may be infinite. For any two distinct points $x,y\in\mathbb R^n$,

$$
|u(x)-u(y)|\le C_n|x-y|\bigl(m_u(x)+m_u(y)\bigr).
$$

The inequality is read in the extended nonnegative reals if either maximal value is infinite.

## Depends on

None.

## Proof depends on

None.

## Sources

- Juha Kinnunen, Sobolev Spaces, Department of Mathematics, Aalto University, 2026 edition, https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf, §5.4, Theorem 5.35, p. 144.
