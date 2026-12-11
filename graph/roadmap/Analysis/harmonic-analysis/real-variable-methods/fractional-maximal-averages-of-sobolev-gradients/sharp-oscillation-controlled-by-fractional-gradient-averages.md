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
- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): require order-one, exponent-one Sobolev membership on every relatively compact open set, not global integrability on the whole space.
- [Weak gradient on a set](../../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/controllability-of-adaptive-cancer-therapy/is-weak-gradient-on.md): the quantity averaged on the right is the Euclidean length of the vector of weak first derivatives.
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)

## Proof depends on

- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md): use $p=1$ on the unit ball and rescale by $z\mapsto x+rz$. The resulting ball-mean inequality has factor $C(n)r$ in every dimension $n\ge1$; multiplication by $r^{\alpha-1}$ and the supremum over the same radii give (5.52).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.5, estimate (5.52) and its preceding ball inequality, p. 150](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=153). The text points to Theorem 5.28 (p. 138) for the ball estimate; for $n>1$ its normalized $L^{n/(n-1)}$ estimate implies the displayed $L^1$ oscillation bound. The unit-ball proof input also covers an interval when $n=1$.
