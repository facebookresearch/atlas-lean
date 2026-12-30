# Compact line sources from peak locations and heights at late times

Fix a known mass $M>0$. For a compactly supported positive Borel measure $\mu$ on
$\mathbb R$ with $\mu(\mathbb R)=M$ and a constant diffusivity $\kappa>0$, define

$$
u_{\kappa,\mu}(t,x)=\frac{1}{\sqrt{4\pi\kappa t}}
\int_{\mathbb R}e^{-(x-y)^2/(4\kappa t)}\,d\mu(y),
\qquad t>0,\quad x\in\mathbb R.
$$

Let $(t_j)_{j\ge1}$ be any known sequence of positive times tending to infinity. At each
time record one global maximizing position $x_j$ and the corresponding height $h_j$.
The units and origins of position, time and temperature are known. If several points
maximize the profile at a sampled time, any one of them may be chosen.

These exact data determine both $\kappa$ and $\mu$. More precisely, suppose two candidates
$(\kappa_1,\mu_1)$ and $(\kappa_2,\mu_2)$ satisfy the hypotheses above with the same $M$.
If for $i\in\{1,2\}$ and every $j\ge1$,

$$
u_{\kappa_i,\mu_i}(t_j,x_j)=h_j=\max_{x\in\mathbb R}u_{\kappa_i,\mu_i}(t_j,x),
$$

then $\kappa_1=\kappa_2$ and $\mu_1=\mu_2$. No spatial snapshot or prior bound on the
support diameter is required. This is a uniqueness statement, not a stability estimate.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): use the kernel on the line at time $\kappa t$.
- [Positive mass in every neighbourhood](../../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/positive-mass-in-every-neighbourhood.md): membership in the support.

## Proof depends on

- [Late heat-peak observations and the analytic branch of critical points](late-heat-peak-observations-and-the-analytic-branch-of-critical-points.md)
- [Identity theorem for analytic functions](../../../../complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md): apply it on a real interval about zero.
- [Functions that agree near a point have the same power series there](../../../../complex-analysis/analytic-function-spaces/analytic-continuation-and-monodromy/power-series-of-agreeing-functions-are-equal.md)
- [Hausdorff moment determinacy on the unit interval](../../../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md): rescale an interval containing both supports.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=113), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), Theorem 3.1.3, (3.1.14)–(3.1.17), printed p. 103 (not read; unverified), for the whole-line heat equation and its Gaussian convolution formula, stated there for initial data given by functions; for a measure the convolution above is taken as the definition of the heat profile.

The main result is derived here.
