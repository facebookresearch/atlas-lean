# Separated cosine modes for insulated heat flow

For an interval of length $L>0$ and constant diffusivity $\kappa>0$, choose an integer $n\geq0$ and set $q_n=n\pi/L$. The function

$$
u_n(x,t)=\cos(q_n x)\exp(-\kappa q_n^2t)
$$

solves the insulated-end heat problem with initial profile $x\mapsto\cos(q_nx)$. The mode for $n=0$ is the constant function $1$, independent of both position and time.

## Depends on

- [Heat problem on an interval with insulated ends](insulated-interval-heat-problem.md)
- [Neumann wavenumber on an interval](../../../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/neumann-wavenumber.md)
- [Sealed-end cosine mode of a cable](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/cos-mode.md): the spatial factor.
- [Real Exp Solution](../../../../ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/instability-of-linear-delay-equations/real-exp-solution.md): the scalar time factor.

## Proof depends on

- [Slope of a sealed-end mode at each point](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/has-deriv-at-cos-mode.md)
- [The slope of a sealed-end mode is differentiable](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/has-deriv-at-deriv-cos-mode.md)
- [Second derivative of a sealed-end mode](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/deriv-deriv-cos-mode.md)
- [Every sealed-end mode has zero slope at x = 0](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/deriv-cos-mode-zero.md)
- [For L ≠ 0, every sealed-end mode has zero slope at x = L](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/deriv-cos-mode-length.md)
- [Scalar exponential solution](../../../../ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/scalar-exp-solution.md)
- [The zeroth sealed-end mode is the constant 1](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/cos-mode-zero-mode.md)

## Informally uses

- [Neumann eigenspaces on the interval from zero to π](../../endpoint-eigenfunctions/neumann-eigenspaces.md): the spatial eigenvalues and eigenfunctions in the coordinate $s=\pi x/L$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.6.3, pp. 238–239, separated spatial and time equations and the displayed building-block solutions, including the zero mode.
