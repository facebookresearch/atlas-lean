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

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): the holomorphic kernel and its derivative are uniformly bounded for $|w|\le r<1$ against the finite circle measure.
- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](../../../cauchy-theory/the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md): use Cauchy’s formula on each smaller circle of radius $r<1$. In the real-part formula the boundary measure is $\operatorname{Re}C(re^{i\theta})\,d\theta/(2\pi)$; setting the interior point to zero gives total mass $\operatorname{Re}C(0)$ for every $r$.
- [Poisson Integral](../../../../potential-theory/poisson-integral-formula-on-a-disc/poisson-integral.md): for fixed $w$ in the disk the real Poisson kernels at relative radius $|w|/r$ converge uniformly in angle as $r\uparrow1$. Their denominators stay bounded away from zero, so this replacement has an error tending to zero against measures of fixed mass.
- [Helly's selection theorem](../../../../../Probability/convergence-of-measures/helly-s-selection-theorem/helly-selection.md): Teschl invokes Lemma A.35 to select a vaguely convergent subsequence. Its proof selects the distribution functions at their continuity points (Lemmas A.34–A.35). For nonzero common mass one can normalize to probabilities; their common support in $[-\pi,\pi]$ prevents loss of mass. For zero common mass all the circle measures vanish.
- [A holomorphic function with holomorphic conjugate is constant](../../../cauchy-theory/cauchy-riemann-equations/exists-eq-on-const-of-differentiable-on.md): the disk integral has the same real part as C. Their holomorphic difference is purely imaginary, so its conjugate is its negative and is also holomorphic. The difference is constant; its value at the origin gives the displayed imaginary constant.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, Theorem 3.19, (3.92)–(3.93), p. 120, and its proof on pp. 120–121; the selection input is Lemma A.35, pp. 329–330, with the distribution-function criterion of Lemma A.34, pp. 328–329. The measure here is written on the circle by identifying the two endpoints of the angle interval.
