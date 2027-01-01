# Entire Hilbert–Schmidt orbits with sharp horizontal growth rates

Let $(X,\mu)$ be a $\sigma$-finite measure space with $H=L^2(X,\mu;\mathbb C)$ separable. For a measurable function $a:X\to\mathbb R$, not necessarily bounded, let $U(t)$ multiply by $e^{-ita(x)}$ on $H$ for real $t$.

Take a nonzero $K\in L^2(X\times X,\mu\otimes\mu;\mathbb C)$ and let $T_K$ be its integral operator, given by $(T_K f)(x)=\int_X K(x,y)f(y)\,d\mu(y)$ almost everywhere. Write

$$
\Delta(x,y)=a(x)-a(y),\qquad d\nu(x,y)=|K(x,y)|^2\,d(\mu\otimes\mu)(x,y).
$$

For real $\alpha\le\beta$, the following are equivalent:

1. $\alpha\le\Delta\le\beta$ almost everywhere for $\nu$.
2. The orbit $t\mapsto U(t)T_KU(-t)$ extends to an entire function $F$ on $\mathbb C$ with values in the Hilbert–Schmidt operators on $H$, holomorphic in their norm. Some finite $C$ satisfies $\|F(is)\|_{\mathrm{HS}}\le C e^{\beta s}$ and $\|F(-is)\|_{\mathrm{HS}}\le C e^{-\alpha s}$ for all $s\ge 0$.

Under these conditions the extension is unique and $F(z)=T_{e^{-iz\Delta}K}$ for every $z\in\mathbb C$. For every real $t$ and every $s\ge 0$,

$$
\|F(t+is)\|_{\mathrm{HS}}\le\|K\|_2 e^{\beta s},\qquad
\|F(t-is)\|_{\mathrm{HS}}\le\|K\|_2 e^{-\alpha s}.
$$

The smallest common prefactor is $\|K\|_2$, even for the bounds restricted to the imaginary axis. The two growth rates recover the endpoints of the smallest admissible band:

$$
\begin{aligned}
\lim_{s\to\infty}\frac{\log\|F(is)\|_{\mathrm{HS}}}{s}
  &=\operatorname*{ess\,sup}_{\nu}\Delta,\\
\lim_{s\to\infty}\frac{\log\|F(-is)\|_{\mathrm{HS}}}{s}
  &=-\operatorname*{ess\,inf}_{\nu}\Delta.
\end{aligned}
$$

## Depends on

- [σ-finite measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md)
- [Multiplication operator on $L^2$](../multiplication-operators-on-l/lp-mul-clm.md)
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md), over $\mathbb C$.
- [Essential supremum of a function](../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md), also applied to $-\Delta$.

## Proof depends on

- [Recovering a kernel energy band from two imaginary-axis estimates](recovering-a-kernel-energy-band-from-two-imaginary-axis-estimates.md), for necessity.
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md), for the norm identity.
- [A dominated series of holomorphic functions is holomorphic](../../../complex-analysis/cauchy-theory/holomorphic-sum-of-dominated-series.md)
- [Complex differentiability implies analyticity for Banach-valued maps](../../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md), with domain $\mathbb C$.
- [Identity theorem for analytic functions](../../../complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md)
- [The $L^p$ norm tends to the $L^\infty$ norm](../../../../MeasureTheory/lp-spaces/essential-supremum/lp-norms-and-the-essential-supremum/tendsto-e-lp-norm-at-top-e-lp-norm-top-o.md), for $e^{\Delta}$ and $e^{-\Delta}$ with respect to $\nu$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=175), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.3, (6.11), printed p. 163 (not read; unverified), for the convention defining the integral operator $T_K$ of a kernel $K$.
- The orbit characterization and sharp bounds are derived here.
