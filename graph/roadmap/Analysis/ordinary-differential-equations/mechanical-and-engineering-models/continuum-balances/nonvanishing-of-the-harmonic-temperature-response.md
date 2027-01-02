# Nonvanishing of the harmonic temperature response

Let $L>0$ and $\omega>0$ be known. On $[0,L]$ consider $c(x)T_t=(p(x)T_x)_x$ with smooth strictly positive conductivity $p$ and heat capacity $c$, both independent of time and temperature. Drive the left end with $T(t,0)=\cos(\omega t)$ and insulate the right end, $p(L)T_x(t,L)=0$. Measure the amplitude $r(x)=|U(x)|$ of the harmonic response $T(t,x)=\operatorname{Re}(e^{i\omega t}U(x))$ at every position, but not its phase. This is the periodic response, not a temperature snapshot during a transient.

All derivatives at an endpoint are one-sided. The harmonic boundary problem

$$(pU')'=i\omega cU,\qquad U(0)=1,\qquad U'(L)=0$$

has a unique smooth complex solution, and $U$ never vanishes on $[0,L]$.

## Depends on

- [Fick's first law](../../../partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/fick-flux.md): only for the sign convention of the conductive flux, $-pT_x$ here; the balance used is the variable-coefficient one stated above.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): existence and uniqueness of the complex amplitude $U$.
- [Product rule for the diffusion term](deriv-mul-deriv.md): splitting the amplitude equation into equations for $r$ and $\phi$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Derivative of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Expansion

Check the heat balance and flux sign against the cited example. Start at $L$ with value one and flux zero. Integrate the derivative of $pU'\overline U$ from a hypothetical zero to $L$ and take imaginary parts. Scale the solution to the drive at zero.

## Sources

For the heat equation only: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, §1.4.2, Example 1.4.5, (1.4.10)–(1.4.11), pp. 18–19. The result is derived here.
