# Circle measure for functions of nonnegative real part

Let $C$ be holomorphic on $\mathbb D=\{w\in\mathbb C:|w|<1\}$ and suppose $\operatorname{Re}C\ge0$. There is a finite positive Borel measure $\nu$ on the unit circle such that

$$C(w)=ic+\int_{|\zeta|=1}\frac{\zeta+w}{\zeta-w}\,d\nu(\zeta),\qquad c=\operatorname{Im}C(0),\qquad \nu(\partial\mathbb D)=\operatorname{Re}C(0).$$

The measure is not assumed to have a density with respect to arclength. In angle coordinates $\zeta=e^{i\theta}$, masses assigned to $-\pi$ and $\pi$ represent the same point of the circle.

## Depends on

- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](../../../cauchy-theory/the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md): use Cauchy’s formula on each smaller circle of radius $r<1$. In the real-part formula the boundary measure is $\operatorname{Re}C(re^{i\theta})\,d\theta/(2\pi)$; setting the interior point to zero gives total mass $\operatorname{Re}C(0)$ for every $r$.
- [Poisson Integral](../../../../potential-theory/poisson-integral-formula-on-a-disc/poisson-integral.md): for fixed $w$ in the disk the real Poisson kernels at relative radius $|w|/r$ converge uniformly in angle as $r\uparrow1$. Their denominators stay bounded away from zero, so this replacement has an error tending to zero against measures of fixed mass.
- [Prokhorov's theorem, sequential form on $\mathbb{R}$](../../../../../Probability/convergence-of-measures/prokhorov-theorem/prokhorov-sequential.md): if the common mass is nonzero, normalize the angle measures to probabilities. They are all supported on $[-\pi,\pi]$, hence tight on the real line. A weakly convergent subsequence supplies a finite limit, supported on that interval. In the zero-mass case the real part is identically zero by the smaller-circle formula.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../cauchy-theory/locally-uniform-limit-of-holomorphic.md): the holomorphic kernel has the expansion $1+2\sum_{j\ge1}(w/\zeta)^j$, uniform for $|w|\le s<1$ and $|\zeta|=1$. The integral against the finite measure is locally a uniform limit of polynomials.
- [A holomorphic function with holomorphic conjugate is constant](../../../cauchy-theory/cauchy-riemann-equations/exists-eq-on-const-of-differentiable-on.md): the disk integral has the same real part as C. Their holomorphic difference is purely imaginary, so its conjugate is its negative and is also holomorphic. The difference is constant; its value at the origin gives the displayed imaginary constant.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, Theorem 3.19, (3.92)–(3.93), p. 120, and its proof on pp. 120–121; the selection input cited there is Lemma A.35, p. 329. The measure here is written on the circle by identifying the two endpoints of the angle interval.
