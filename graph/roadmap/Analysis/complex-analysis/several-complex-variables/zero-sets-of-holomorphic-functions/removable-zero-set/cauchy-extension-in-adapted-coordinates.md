# A local Cauchy extension across a zero set in adapted coordinates

Let $N$ be the zero set in a domain $U\subseteq\mathbb C^n$ of a holomorphic $g$ not identically zero, and let $f$ be holomorphic on $U\setminus N$ and locally bounded in $U$. At each $p\in N$ one can choose complex affine coordinates centered at $p$, writing $z=(z',z_n)$, and positive $r,\epsilon$ such that the cylinder $\{\|z^{\prime}\|<\epsilon,\ |z_n|\le r\}$ lies in $U$ and $g(z',\xi)\ne0$ when $\|z'\|<\epsilon$ and $|\xi|=r$. On the corresponding cylinder $\|z'\|<\epsilon$, $|z_n|<r$ in $U$, a holomorphic extension is given by

$$F(z',z_n)=\frac{1}{2\pi i}\int_{|\xi|=r}\frac{f(z',\xi)}{\xi-z_n}\,d\xi,$$

with the circle oriented positively. In particular $F=f$ at every point of the cylinder outside $N$.

## Depends on

- [Local boundedness across a holomorphic zero set](local-boundedness-across-a-zero-set.md)
- [Curve Integral circle Path](../../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/curve-integral-circle-path.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on


- [Identity theorem for holomorphic maps](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): some complex line through $p$ has a nonzero restriction of $g$; otherwise $g$ would vanish throughout a neighborhood.
- [A holomorphic function not identically zero has finitely many zeros in a disc](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/finite-zeros-in-ball-of-not-identically.md): on each nearby slice the nonzero boundary values rule out the identically zero function, and only isolated zeros occur inside the circle.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md): apply one-variable removal in small discs about the slice zeros; local boundedness supplies the required bound.
- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](../../../cauchy-theory/the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md): Cauchy’s circle formula for the extended slice recovers its values away from $N$.
- [A common zero-free circle for nearby slices](uniform-zero-free-slice-circle.md)
- [Differentiating a fixed-circle Cauchy integral](differentiate-fixed-circle-cauchy.md)

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §1.6, Theorem 1.6.1 and its proof, pp. 40–41.
