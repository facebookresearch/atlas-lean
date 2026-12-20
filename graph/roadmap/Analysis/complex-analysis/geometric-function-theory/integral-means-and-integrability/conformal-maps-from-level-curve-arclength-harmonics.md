# Conformal maps from level-curve arclength harmonics

Let $f$ be holomorphic and injective on the open unit disc, with $f(0)=0$, $f'(0)=1$. Measure along the curves $\theta\mapsto f(re^{i\theta})$, $0<r<1$. Their angles are **source angles**, with a fixed origin and orientation, not Euclidean angles about the pole or arclength parameters. Let $D$ be a chosen set of positive integers. At orders $k\in\{0\}\cup D$ measure the complex arclength harmonics

$$L_k(r)=\frac{1}{2\pi r}\int_0^{2\pi}e^{-ik\theta}\,\left|\frac{d}{d\theta} f(re^{i\theta})\right|\,d\theta.$$

Thus $2\pi r L_0(r)$ is the perimeter. For each order it suffices to have exact data on a set of labeled radii accumulating at zero or at an interior point of $(0,1)$. No boundary regularity or perimeter at $r=1$ is assumed.

The perimeter profile determines the absolute values $b_j$ of the Taylor coefficients of the normalized holomorphic square root of $f'$. On the support $I=\{j:b_j>0\}$ join $j$ to $j+k$ whenever $k\in D$ and both endpoints are present. The complex harmonics determine the relative coefficient phases along every edge. **All partner maps** are obtained by assigning one unit phase to each connected component, fixing the component containing zero by the normalization, and retaining exactly the primitives that pass the injectivity test below. In particular, a connected graph determines a realizable map uniquely. When $\sum_{j\ge1}b_j<\sqrt2-1$, every component choice is realizable provided the coefficient data are consistent, so connectivity is also necessary for uniqueness in fixed coordinates.

For perimeter data alone, put $B_m=\sum_{i+j=m} b_i b_j$, with nonnegative indices throughout. The ordinary Euclidean area inside the level curve satisfies the simultaneous upper bounds

$$\operatorname{area}(f(r\mathbb D))\le\pi\sum_{m\ge0}\frac{B_m^2}{m+1}r^{2m+2},\qquad 0<r<1.$$

Equality at one positive radius is equivalent to equality at all radii: the product of the two coefficient phases must be the same for every pair of supported indices with the same sum. In the small-coefficient class above this bound is attained for **every prescribed perimeter profile in the class**, simultaneously in $r$. In general no univalence of the aligned candidate is presumed. Even normalized univalent polynomials can have identical perimeter profiles and different enclosed areas.

## Depends on

- [Normalized univalent functions with their Taylor coefficients](../univalent-functions/hadamard-products-of-univalent-functions/class-s.md): the normalized map belongs to class $S$ on the disc.

## Proof depends on

- [An injective holomorphic map has nonvanishing derivative](../injective-holomorphic-maps/deriv-ne-zero-of-inj-on.md): gives the normalized holomorphic square root of $f'$.
- [Identity theorem for agreement on a sequence](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-agreement-on-a-sequence.md): uniqueness of the power-series coefficients of each record from samples on accumulating radii.
- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): the circle integral of $|f'|^2$ in terms of its Taylor coefficients.
- [Area of the image of an open subset of the unit disc](../univalent-functions/integral-means-and-integrability/area-of-the-image-of-an-open-subset-of-the-disc.md): the enclosed area as the integral of $|f'|^2$ over $|z|<r$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=29), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.3, Example 1.4.6, (1.4.13), printed p. 19, for the Laplace equation; Example 1.4.7, (1.4.14)–(1.4.15), same page, for the Cauchy–Riemann equations and harmonicity of the real and imaginary parts; §6.4.1, (6.4.1), (6.4.3)–(6.4.9), printed pp. 226–227, for the polar Laplacian and separated harmonic modes including the radial logarithm. The arclength data test, partner classification and length-to-area estimates are deductions here.
