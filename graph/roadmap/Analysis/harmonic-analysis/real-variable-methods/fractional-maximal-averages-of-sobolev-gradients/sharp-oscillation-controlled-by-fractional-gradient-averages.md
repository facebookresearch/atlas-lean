# Sharp oscillation controlled by fractional gradient averages

Let $n\ge1$, let $0\le\alpha<1$, and let $u\in W^{1,1}_{\mathrm{loc}}(\mathbb R^n)$ be real valued, so $u$ and its first weak derivatives are locally Lebesgue integrable. For every center $x$ and every finite $R>0$,

$$
\sup_{0<r<R}\frac{r^{\alpha-1}}{|B(x,r)|}\int_{B(x,r)}|u(z)-u_{B(x,r)}|\,dz
\ \le\ C(n)\,M_{\alpha,R}(|\nabla u|)(x).
$$

Here $u_B=|B|^{-1}\int_B u$, $|\nabla u|$ is the Euclidean length of the weak gradient, and the right side takes the supremum of $r^\alpha$ times its mean over the same balls. The left side is the fractional sharp maximal function of order $1-\alpha$.

## Depends on

- [Fractional maximal function with a radius cutoff](fractional-maximal-function-with-a-radius-cutoff.md)
- [Spatial mean](../../../function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)

## Proof depends on

- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md): apply the exponent-one mean Poincaré inequality on each ball: the mean of $|u-u_B|$ is at most $C(n)r$ times the mean of $|\nabla u|$. The unit-ball estimate scales by $r$. Multiply by $r^{\alpha-1}$ and take the supremum over $0<r<R$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.5, estimate (5.52) and its preceding ball inequality, p. 150](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=153).
