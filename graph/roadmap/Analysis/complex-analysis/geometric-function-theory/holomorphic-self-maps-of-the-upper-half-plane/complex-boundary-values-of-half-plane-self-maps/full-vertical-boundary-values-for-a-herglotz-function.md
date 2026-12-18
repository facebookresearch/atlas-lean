# Full vertical boundary values for a Herglotz function

Let $F:\mathbb C_+\to\mathbb C_+$ be holomorphic with associated positive Borel measure $\mu$ in the representation

$$F(z)=a+bz+\int_{\mathbb R}\left(\frac1{t-z}-\frac{t}{1+t^2}\right)d\mu(t),\qquad a\in\mathbb R,\quad b\ge0,\quad \int_{\mathbb R}\frac{d\mu(t)}{1+t^2}<\infty.$$

Then the vertical limit $\lim_{y\downarrow0}F(x+iy)$ exists in $\mathbb C\cup\{\infty\}$ for Lebesgue-almost every $x$ and for $\mu$-almost every $x$. It is a finite complex number for Lebesgue-almost every $x$. The assertion for the representing measure allows the value $\infty$, meaning that the modulus tends to infinity.

## Depends on

- [Upper Half Plane](../../../../../AlgebraicGeometry/hodge-theory/limiting-hodge-structures/upper-half-plane.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphic means complex differentiable at every point of the open domain.
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) and [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md): integrate the compensated complex kernel as one function; it is the weighted mass, not necessarily the total mass, that is finite.
- [Chart Infty](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/chart-infty.md): the target has a single point at infinity; convergence to it for finite values is divergence in modulus.

## Proof depends on

- [Two half-plane maps from the principal square root](two-half-plane-maps-from-the-principal-square-root.md): apply the finite imaginary-part limits to $G$ and $iG$ on a common set of full Lebesgue measure. Here each auxiliary map has its own representing measure by Theorem 3.20; only the Lebesgue exceptional sets are combined. They give both components of the limit of $G$ there. Squaring gives the finite limit of $F$, without assuming a principal-value integral for its real part.
- [Lebesgue decomposition of a measure](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md): the absolutely continuous part inherits the full Lebesgue-measure set. On a carrier of the singular continuous part use $\operatorname{Im}F\to+\infty$. At a point of mass $m>0$, the positive kernel in (3.96) contributes at least $m/y$ to $\operatorname{Im}F(x+iy)$, so $|F(x+iy)|\to\infty$.
- [Monotonicity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md) and [Integral of a constant on a set](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the Poisson kernel $y/((t-x)^2+y^2)$ dominates $y^{-1}\mathbf1_{\{x\}}(t)$, and the linear term $by$ is nonnegative.

## Expansion

Attach the imaginary-part boundary theorem (Teschl, §3.4, Theorem 3.27, p. 126): finite Lebesgue-almost-everywhere limits for each auxiliary map, and divergence to $+\infty$ on a carrier of the singular continuous part of the original measure.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=138), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, [Theorem 3.20, (3.94)–(3.96), p. 121](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=133); Corollary 3.29, (3.112) and proof, pp. 126–127; Theorem 3.27, (3.110)–(3.111), p. 126, and the atom limit of Lemma 3.25, (3.108), p. 125.
