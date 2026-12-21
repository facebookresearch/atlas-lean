# Full vertical boundary values for a Herglotz function

Let $F:\mathbb C_+\to\mathbb C_+$ be holomorphic with associated positive Borel measure $\mu$ in the representation

$$F(z)=a+bz+\int_{\mathbb R}\left(\frac1{t-z}-\frac{t}{1+t^2}\right)d\mu(t),\qquad a\in\mathbb R,\quad b\ge0,\quad \int_{\mathbb R}\frac{d\mu(t)}{1+t^2}<\infty.$$

Then the vertical limit $\lim_{y\downarrow0}F(x+iy)$ exists in $\mathbb C\cup\{\infty\}$ for Lebesgue-almost every $x$ and for $\mu$-almost every $x$. It is a finite complex number for Lebesgue-almost every $x$. The assertion for the representing measure allows the value $\infty$, meaning that the modulus tends to infinity.

## Depends on

- [Real-line representing data of a Herglotz–Nevanlinna function](../imaginary-axis-growth-and-representing-measures/representing-data-on-the-real-line.md)
- [Upper Half Plane](../../../../../AlgebraicGeometry/hodge-theory/limiting-hodge-structures/upper-half-plane.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphic means complex differentiable at every point of the open domain.
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) and [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md): integrate the compensated complex kernel as one function; it is the weighted mass, not necessarily the total mass, that is finite.
- [Chart Infty](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/chart-infty.md): the target has a single point at infinity; convergence to it for finite values is divergence in modulus.

## Proof depends on

- [Two half-plane maps from the principal square root](two-half-plane-maps-from-the-principal-square-root.md): the auxiliary maps $G=\sqrt F$ and $iG$.
- [Circle measure for functions of nonnegative real part](../boundary-measures-under-the-cayley-map/circle-measure-for-functions-of-nonnegative-real-part.md) and [Circle mass at the Cayley pole and the linear coefficient](../boundary-measures-under-the-cayley-map/circle-mass-at-the-cayley-pole-and-the-linear-coefficient.md): the real-line representations of the two auxiliary maps, each with its own measure.
- [Vertical limits of the imaginary part of a Herglotz function](vertical-limits-of-the-imaginary-part.md): finite limits for $\operatorname{Im}G$ and $\operatorname{Im}(iG)$ Lebesgue-almost everywhere, and divergence of $\operatorname{Im}F$ to $+\infty$ almost everywhere for the singular continuous part of $\mu$.
- [Lebesgue decomposition of a measure](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md): the absolutely continuous and singular parts of $\mu$ relative to Lebesgue measure.
- [Boundary height test for a point mass](../boundary-recovery-of-herglotz-measures/boundary-height-test-for-a-point-mass.md): the limit of $y\operatorname{Im}F(x+iy)$ at each atom of $\mu$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=138), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, [Theorem 3.20, (3.94)–(3.96), p. 121](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=133); Corollary 3.29, (3.112) and proof, pp. 126–127; Theorem 3.27, (3.110)–(3.111), p. 126, and the atom limit of Lemma 3.25, (3.108), p. 125.
