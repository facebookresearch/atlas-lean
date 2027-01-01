# The step of a linear stochastic hybrid system is a Markov kernel

Let $Q$ be a finite set of locations, let $n\ge0$, and for each $\ell\in Q$ let $a_\ell=(a_{\ell,1},\dots,a_{\ell,n})$ be a vector of positive integers. Let $E$ be a finite set of edges; each edge $e$ has a source $\sigma(e)\in Q$, a target $\tau(e)\in Q$, a guard $G_e\subseteq[0,\infty)^n$ given by a finite conjunction of linear inequalities, strict or not, between integer combinations of the coordinates and integers, and a set of coordinates it resets to $0$; write $\rho_e(y)$ for $y$ with those coordinates set to $0$. Assume that for every $\ell\in Q$ every point of $[0,\infty)^n$ lies in the guard of at least one edge with source $\ell$. Give the state space $S=Q\times[0,\infty)^n$ the product of the discrete $\sigma$-algebra on $Q$ and the Borel $\sigma$-algebra, and for $\ell\in Q$ and $y\in[0,\infty)^n$ write $E_\ell(y)=\{e\in E:\sigma(e)=\ell,\ y\in G_e\}$. Then $E_\ell(y)$ is never empty, and

$$
\kappa\big((\ell,x),A\big)=\int_0^\infty e^{-T}\,\frac1{|E_\ell(x+Ta_\ell)|}\sum_{e\in E_\ell(x+Ta_\ell)}\mathbf 1_A\big(\tau(e),\rho_e(x+Ta_\ell)\big)\,dT
$$

for measurable $A\subseteq S$ defines a Markov kernel on $S$: the law of the state reached from $(\ell,x)$ by flowing for an exponential delay $T$ of mean $1$ and then taking an edge drawn uniformly among those enabled at $x+Ta_\ell$, given $T$.

## Depends on

- [A probability law at every input](../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md): Markov kernels.
- [Moments of the exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-pow-exp-measure.md): the exponential law $\operatorname{Exp}(r)$, with density $re^{-rx}$ on $[0,\infty)$.

## Proof depends on

- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): continuous maps are Borel measurable.
- [Strict comparison of measurable maps](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-strict-comparison.md): the strict comparison set of two measurable real maps is measurable.
- The non-strict comparison set of two measurable real maps is measurable (Mathlib, `measurableSet_le`).
- [Measurability of a nonnegative parameter integral](../../../harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/measurability-of-a-nonnegative-parameter-integral.md): measurability in the parameter of a nonnegative integral of a jointly measurable function.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): monotone convergence, for countable additivity of the delay mixture.
- [Moments of the exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-pow-exp-measure.md): the moment of order $0$, the total mass $1$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
