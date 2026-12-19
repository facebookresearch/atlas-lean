# Interior weak form of a split drift

Let $\Omega\subset\mathbb R^d$ be open and $u\in C^1(\Omega)$ real. Take locally bounded measurable real coefficients $a_{jk},b_j,c$ and $f\in L^1_{\mathrm{loc}}(\Omega)$. Consider the interior equation

$$\sum_{j,k}\partial_k(a_{jk}\partial_j u)+\tfrac12\sum_j\bigl[\partial_j(b_j u)+b_j\partial_j u\bigr]+cu=f.$$

Its weak formulation requires, for every real $\varphi\in C_c^1(\Omega)$,

$$\int_\Omega\!\left[-\sum_{j,k}a_{jk}(\partial_j u)(\partial_k\varphi)+\tfrac12\sum_j b_j\bigl((\partial_j u)\varphi-u\partial_j\varphi\bigr)+cu\varphi\right]dx=\int_\Omega f\varphi\,dx.$$

Only the divergence half of the drift transfers its derivative to the test. When the coefficients $a_{jk},b_j,c$, the forcing $f$ and the field $u$ are smooth on $\Omega$, the identity for every $C^1_c(\Omega)$ test is equivalent to the differential equation holding at every point of $\Omega$; with discontinuous coefficients the integral identity does not differentiate any coefficient. No boundary data are imposed.

## Depends on

- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): all terms are integrable on the compact support of each test under the stated local bounds.
- [The full derivative of a distribution](exists-fderiv-distribution.md): the outer derivatives act on locally integrable fluxes. A distributional derivative transfers to a smooth test with a minus sign; the displayed weak formulation itself uses compactly supported $C^1$ tests.

## Proof depends on

- [Integration by parts on `ℝⁿ`](../../../Probability/stochastic-calculus/fokker-planck-equation/integral-mul-pderiv-eq-neg.md): in the smooth case integrate the flux $a_{jk}\partial_j u$ by parts in $x_k$, and $b_j u$ by parts in $x_j$. The other drift term already differentiates $u$. Compact support inside $\Omega$ removes all boundary terms.
- [Test function on an open set](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): for the converse with smooth data, compactly supported smooth tests are among the $C^1$ tests. If the continuous residual were nonzero at some point, it would have a fixed strict sign near that point, contradicting the identity on a nonzero nonnegative smooth bump there.
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md): a smooth compactly supported bump inside the sign neighborhood suffices for this converse.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=356), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.4.1, Example 11.4.1, part 2, (11.4.3)–(11.4.4), p. 346. Ivrii states the smooth equivalence and uses the integral identity as the weak formulation. The local boundedness assumptions here ensure that all displayed integrals exist.
