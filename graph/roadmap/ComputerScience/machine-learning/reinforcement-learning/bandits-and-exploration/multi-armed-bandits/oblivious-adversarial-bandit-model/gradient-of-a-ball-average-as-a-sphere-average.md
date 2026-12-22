# Gradient of a ball average as a sphere average

Let $d \ge 1$ and $\delta > 0$, let $B$ be a random vector distributed uniformly on the closed unit ball $\mathbb B$
of $\mathbb R^d$ (Lebesgue measure on $\mathbb B$, normalized), and let $S$ be a random vector with the
[uniform law on the unit sphere](../../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md)
$\mathbb S$ of $\mathbb R^d$. For every continuously differentiable function $\ell : \mathbb R^d \to \mathbb R$, the
average $\hat \ell(x) = \mathbb E\, \ell(x + \delta B)$ over the ball of radius $\delta$ around $x$ is differentiable on
$\mathbb R^d$, and its [gradient](../../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md) is

$$
\nabla \hat \ell(x) = \frac{d}{\delta}\, \mathbb E\big[\ell(x + \delta S)\, S\big]
\qquad \text{for every } x \in \mathbb R^d .
$$

## Depends on

- [Sphere Law](../../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md)
- [Gradient of a function on Euclidean coordinate space](../../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Fréchet derivative of a composition](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md)
- [Integral of a derivative on an ordered interval](../../../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Surface measure of the unit sphere as a cone measure](../../../../../../MeasureTheory/haar-measure/surface-measure-of-the-unit-sphere-as-a-cone-measure.md)
- [Total mass of the sphere measure of a Haar measure](../../../../../../MeasureTheory/haar-measure/total-mass-of-the-sphere-measure-of-a-haar-measure.md)
- [Sphere Law](../../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md)
- [Gradient of a function on Euclidean coordinate space](../../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 6.1, Lemma 6.2, p. 91, and its proof, pp. 91–92, with Lemma 6.1, p. 90. The source states the lemma for every differentiable $\ell$; the statement asks for a continuous gradient. The identity printed in Lemma 6.1 lacks a factor $1/\delta$; Lemma 6.2 is stated with it.
