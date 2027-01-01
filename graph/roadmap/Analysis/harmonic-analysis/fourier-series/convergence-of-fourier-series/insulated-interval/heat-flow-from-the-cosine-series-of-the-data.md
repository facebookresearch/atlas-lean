# Cosine-series solution of the insulated heat problem

Let a wire of length $L>0$ have constant diffusivity $\kappa>0$. Let $f:[0,L]\to\mathbb R$ have cosine coefficients $a_n$ as in the definition of $U_f$. Assume its cosine series represents $f$ at every interior point, that is, for $0<x<L$ and $q_n=n\pi/L$,

$$
f(x)=\frac{a_0}{2}+\sum_{n=1}^{\infty}a_n\cos(q_n x).
$$

The cosine-series temperature field $U_f$ solves the heat equation $u_t=\kappa u_{xx}$ in the interior for $t>0$, with zero spatial derivative at both endpoints for $t>0$ and $U_f(x,0)=f(x)$ for $0<x<L$.

## Depends on

- [Heat problem on an interval with insulated ends](insulated-interval-heat-problem.md)
- [Cosine-series temperature field on an interval](cosine-series-temperature-field.md)

## Proof depends on

- [Separated cosine modes for insulated heat flow](separated-cosine-modes.md): the constant mode has weight $a_0/2$.
- [Sealed-end modes are bounded by 1 in absolute value](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/abs-cos-mode-le.md)
- [Bounding an interval integral by an integrable function](interval-integral-bound-by-an-integrable-function.md): bound the coefficient integrals by the integral of $|f|$.
- [Slope of a sealed-end mode at each point](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/has-deriv-at-cos-mode.md)
- [The slope of a sealed-end mode is differentiable](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/has-deriv-at-deriv-cos-mode.md)
- [Scalar exponential solution](../../../../ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/scalar-exp-solution.md)
- [Absolute bound for the real sine](../dirichlet-problem-on-a-rectangle/sine-absolute-bound.md)
- [Order comparison of real exponentials](order-comparison-of-real-exponentials.md)
- [Summability of polynomially weighted exponential decay](polynomial-weight-on-a-decaying-exponential.md): for $t\ge\delta>0$, use $c=\kappa(\pi/L)^2\delta$ and powers $j=0,1,2$ for the field and its derivatives.
- [Summability from a norm bound outside a finite set](summability-from-a-bound-outside-a-finite-set.md): for convergence at a base point.
- [Differentiating a series on a preconnected open set](differentiate-a-series-on-an-open-connected-set.md): twice on the real line in space and once on $(\delta,\infty)$ in time.
- [Restricting a derivative to a set](restricting-a-derivative-to-a-set.md): at $0$ and $L$ take derivatives within $[0,L]$.

## Expansion

Identify the ordinary partial-sum limit in the definition of $U_f$ with the sum used by the differentiation theorem at positive times. Verify the coefficient bound and the summable majorants for the time derivative and both spatial derivatives on strips bounded away from zero. Then differentiate the named field and restrict its spatial derivatives to the wire at the endpoints. Keep the initial series hypothesis separate. The cited superposition formula does not supply this justification.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, ed. 6, version 6.11, §4.4.2, [Theorem 4.4.1](https://github.com/jirilebl/diffyqs/blob/066f96506d0954cc3efb900db0d68d121733b2dc/ch-fourier-and-pde.tex#L2419-L2449) (coefficient convention for piecewise smooth data), and [§4.6.3](https://github.com/jirilebl/diffyqs/blob/066f96506d0954cc3efb900db0d68d121733b2dc/ch-fourier-and-pde.tex#L3828-L3906) (insulated ends and superposition). See also the [version 6.12 PDF, p. 220](https://www.jirka.org/diffyqs/diffyqs.pdf#page=220) and [pp. 238–239](https://www.jirka.org/diffyqs/diffyqs.pdf#page=238), 11 December 2026. The representation at interior points is a hypothesis, not a conclusion about arbitrary data.
- Mathlib, [summability with a polynomial weight](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Exp.lean#L476-L480) and [termwise differentiation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/SmoothSeries.lean#L89-L96), for the separate estimates and differentiation criterion, not an identification of the resulting sum with the temperature field.

## Related topics

- [Bounded coefficients give a solution of the cable equation for t > 0](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/is-cable-solution-cable-series-of-bounde.md): the cable equation has an additional loss term, so it is not the insulated heat equation.
- [Interchange of limits and derivatives on a closed interval](../../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-within-at-of-tendsto-uniformly.md): an alternative route using closed subintervals.
