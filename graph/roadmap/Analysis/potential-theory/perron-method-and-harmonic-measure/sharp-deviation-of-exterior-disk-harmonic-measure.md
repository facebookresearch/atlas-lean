# Sharp deviation of exterior-disk harmonic measure from uniform measure

Fix $r>a>0$ and $z=re^{i\theta}$. On the boundary circle $|w|=a$ let $m$ be uniform probability measure. Let $\omega_z$ represent evaluation at $z$ of the bounded exterior harmonic extension of continuous real boundary data. With $q=a/r$ one has

$$
\sup_{E\ {\rm Borel}}|\omega_z(E)-m(E)|=\frac{2}{\pi}\arcsin q.
$$

The open arc about $ae^{i\theta}$ of angular half-width $\arccos q$ attains the positive difference. In the dual norm on continuous real data the answer is twice as large:

$$
\sup_{\substack{g\ \mathrm{continuous}\\\|g\|_\infty\le1}}\left|\int g\,d\omega_z-\int g\,dm\right|=\frac{4}{\pi}\arcsin q.
$$

The second supremum is not attained at any finite $r>a$. Thus the worst error over the unit ball of continuous boundary data is asymptotic to $4a/(\pi r)$ as $r\to\infty$, independently of $\theta$.

## Depends on

- [Poisson Integral](../poisson-integral-formula-on-a-disc/poisson-integral.md)

## Proof depends on

- [The bounded exterior-disc Dirichlet solution tends to the boundary mean](../harmonic-functions-in-the-plane/bounded-exterior-disk-solution-and-its-value-at-infinity.md), for the bounded exterior Dirichlet formula and uniqueness.
- [Finite measures are determined by integrals of bounded continuous functions](../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md), for identifying $\omega_z$ with a measure with continuous density against $m$.
- [For $0<q<1$, the kernel $\frac{1-q^2}{1-2q\cos t+q^2}$ exceeds $1$ exactly when $\cos t>q$, and its normalized integral over $|t|<\arccos q$ is $1-\arccos q/\pi$](arc-integral-of-the-exterior-poisson-kernel.md), for the sign of the density minus one and the mass of the arc.
- [Total variation of a measure given by an integrable density](../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/density-variation.md), for the total variation $\int|f|\,dm$ of the signed measure $f\,dm$.
- [The total variation distance is twice the supremum over events](../../../MeasureTheory/signed-vector-measures/vectors-of-signed-measures/two-mul-i-sup-e-norm-sub-eq-etv-dist.md), for the Borel supremum.
- [Exact variation norm of signed integration](../../../MeasureTheory/integration/compact-riesz-representations/norm-signed-integral-dual-eq-total-varia.md), for the supremum over continuous tests bounded by one.
- [For a continuous real density of mean zero on a circle, the set where it is positive has the largest signed mass, and no continuous test function bounded by one attains the integral of its absolute value when it changes sign and its zero set has empty interior](attainment-of-signed-mass-suprema-for-a-zero-mean-continuous-density.md), for attainment by the arc and non-attainment by continuous tests.
- [Inverting sine on its increasing half-period](../../special-functions/elementary-transcendental-functions/principal-real-arcsine/inverting-sine-on-its-increasing-half-period.md), for $\arcsin$.
- $\arccos x=\pi/2-\arcsin x$, and $\arcsin$ has derivative $1$ at $0$ (Mathlib, `Real.arccos_eq_pi_div_two_sub_arcsin`, `Real.hasDerivAt_arcsin`).

## Expansion

- Settle the two lemma pages linked under `## Proof depends on` after the exterior Dirichlet page; they are own results whose derivations are given with the change that adds them.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=239), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.2, Exercise 6.4.2(a), (6.4.16)–(6.4.18), printed pp. 229–230, for the setting: the bounded solution of the Dirichlet problem outside a disk. The main result is derived here.
