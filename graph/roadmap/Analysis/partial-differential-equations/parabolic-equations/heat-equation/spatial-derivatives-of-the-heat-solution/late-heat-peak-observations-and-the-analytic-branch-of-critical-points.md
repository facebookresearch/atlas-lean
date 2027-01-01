# Late heat-peak observations and the analytic branch of critical points

Let $\mu$ be a compactly supported positive Borel measure on $\mathbb R$ of known finite
mass $M>0$, and let $\kappa>0$ be a constant diffusivity. Define the heat profile by

$$
u(t,x)=\frac{1}{\sqrt{4\pi\kappa t}}
\int_{\mathbb R} e^{-(x-y)^2/(4\kappa t)}\,d\mu(y),
\qquad t>0,\quad x\in\mathbb R.
$$

For every $t>0$ a global maximum exists. Every maximizing position lies in the closed
interval from the least to the greatest point of $\operatorname{supp}\mu$, which may be
a singleton. Choose any such position $x(t)$ and write $h(t)=u(t,x(t))$. As $t\to\infty$,

$$
\sqrt t\,h(t)\longrightarrow\frac{M}{\sqrt{4\pi\kappa}},
\qquad x(t)\longrightarrow c=\frac1M\int_{\mathbb R} y\,d\mu(y).
$$

Put $s=1/(4\kappa t)$. There are open intervals $U$ about $0$ and $W$ about $c$ and a
real-analytic function $X:U\to W$ with $X(0)=c$ such that for $(s,x)\in U\times W$,

$$
\int_{\mathbb R}(x-y)e^{-s(x-y)^2}\,d\mu(y)=0
\quad\Longleftrightarrow\quad x=X(s).
$$

For all sufficiently large $t$, the profile has exactly one global maximum,
at $X(1/(4\kappa t))$. The function

$$
H(s)=\frac1M\int_{\mathbb R}e^{-s(X(s)-y)^2}\,d\mu(y)
$$

is real analytic near zero, with $H(0)=1$. At those late times,
$H(1/(4\kappa t))=\sqrt{4\pi\kappa t}\,h(t)/M$. No uniqueness is assumed at earlier times.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): use the kernel on the line at time $\kappa t$.
- [Positive mass in every neighbourhood](../../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/positive-mass-in-every-neighbourhood.md): membership in the support.
- [Real-analytic functions on open sets](../../../../potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): use one real variable.

## Proof depends on

- [The support of a measure is conull](../../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/support-of-a-measure-is-conull.md) on the real line.
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Fermat's theorem at a local minimum](../../../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md): apply it to the negative of the profile.
- [Analyticity of locally uniform limits of holomorphic functions](../../../../complex-analysis/several-complex-variables/locally-uniform-limits-of-holomorphic-functions/analytic-on-nhd-of-tendsto-locally-unifo.md)
- [A holomorphic zero set as a graph in prescribed coordinates](../../../../complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/a-holomorphic-zero-set-as-a-graph-in-prescribed-coordinates.md)
- [Substitution preserves local analyticity](../../../../calculus-in-normed-spaces/analytic-maps/composition-of-analytic-maps/substitution-preserves-local-analyticity.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=113), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), Theorem 3.1.3, (3.1.14)–(3.1.17), printed p. 103 (not read; unverified), for the whole-line heat equation and its Gaussian convolution formula, stated there for initial data given by functions; for a measure the convolution above is taken as the definition of the heat profile.

The main result is derived here.
