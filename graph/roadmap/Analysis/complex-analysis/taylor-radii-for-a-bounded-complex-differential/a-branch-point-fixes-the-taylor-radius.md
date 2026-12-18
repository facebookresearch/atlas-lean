# A branch point fixes the Taylor radius

For $M,\delta>0$ and $m>1$ suppose that $p_m=m/(m-1)$ is not an integer. Let $a_m=(m\,2^{1/m}/(m-1))\,\delta/M$. The Taylor series at zero of the solution germ $w_m$ has radius exactly $a_m$: the germ extends holomorphically throughout $|z|<a_m$, and $-a_m$ is a branch point for the powered factor in the separated solution. In particular the germ has no single-valued holomorphic extension across that point from this disc.

## Depends on

- [A root field on the state disc](a-root-field-on-the-state-disc.md)
- [Holomorphic Germs](../several-complex-variables/rings-of-convergent-power-series/holomorphic-germs.md)
- [Taylor Series](../several-complex-variables/rings-of-convergent-power-series/taylor-series.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Separated solution of the root equation](separated-solution-of-the-root-equation.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/principal-logarithm-holomorphic.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): apply on every concentric closed disc with radius less than $a_m$.

## Expansion

Attach the power-branch calculation from J. C. Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*, “The Complex Power Function”](https://complex-analysis.com/content/power_function.html), English web edition (2024), opening definition and integer-indexed branch formula. Comparing adjacent indices using the exponential addition law gives the multiplier $e^{2\pi i p_m}$; the logarithms of $1$ in Ponce, chapter 2, “The Logarithmic Function,” Example 2, exclude $1$ for nonintegral $p_m$. Apply this deduction to $w=1+z/a_m$; Teschl, §4.1, p. 113, gives the ODE solution and states its branch-point obstruction, not the multiplier calculation.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=124), AMS Graduate Studies in Mathematics 140, §4.1, printed p. 113, the branch-point and convergence-radius sentence following the explicit solution on p. 113, here restricted to a nonintegral exponent in that formula.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=15), v1.10, §1.2.1, Proposition 1.2.1, p. 15, states the exponential addition law used to compare adjacent power values.
- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, ed. 1.6, §3.4, Proposition 3.4.2(a), p. 48. (not read; unverified)
