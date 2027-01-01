# Range of harmonic temperature amplitudes

Let $L>0$ and $\omega>0$ be known. On $[0,L]$ consider $c(x)T_t=(p(x)T_x)_x$ with smooth strictly positive conductivity $p$ and heat capacity $c$, both independent of time and temperature. Drive the left end with $T(t,0)=\cos(\omega t)$ and insulate the right end, $p(L)T_x(t,L)=0$. Measure the amplitude $r(x)=|U(x)|$ of the harmonic response $T(t,x)=\operatorname{Re}(e^{i\omega t}U(x))$ at every position, but not its phase. This is the periodic response, not a temperature snapshot during a transient.

For every prescribed smooth positive $c$, the possible smooth real amplitude profiles are exactly those satisfying

$$r(0)=1,\quad r>0\ \text{on }[0,L],\quad r'(x)<0\ (0\le x<L),\quad r'(L)=r''(L)=r^{(3)}(L)=0,\quad r^{(4)}(L)>0.$$

All derivatives at an endpoint are one-sided.

## Depends on

- [Fick's first law](../../../partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/fick-flux.md): only for the sign convention of the conductive flux, $-pT_x$ here; the balance used is the variable-coefficient one stated above.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Nonvanishing of the harmonic temperature response](nonvanishing-of-the-harmonic-temperature-response.md)
- [Amplitude and phase equations for harmonic heat flow](amplitude-and-phase-equations-for-harmonic-heat-flow.md)
- [Product rule for the diffusion term](deriv-mul-deriv.md): splitting the amplitude equation into equations for $r$ and $\phi$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the integral forms behind the quadratures and the endpoint formula.
- Differentiating a primitive of a continuous function (Mathlib, `intervalIntegral.integral_hasDerivAt_right`).
- [Taylor expansion from one endpoint of a segment to the other](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-expansion-with-integral-remainder-along-a/taylor-expansion-from-one-endpoint-of-a-segment.md): use the one-sided formula at the insulated end, by a limit from interior segments.
- [Smoothness of fixed-interval integrals](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/smoothness-of-fixed-interval-integrals.md): at an endpoint extend to each required finite order by the endpoint Taylor polynomial on the other side.

## Expansion

Check the heat balance and flux sign against the cited example. Write $t=L-x$, $R(t)=r(L-t)$, $A(t)=R'(t)/t^3$ and $B(t)=t^{-1}\int_0^t c(L-u)R(u)^2\,du$ for $t>0$. Extend $A,B$ smoothly by Taylor's formula and averaging. For sufficiency set

$$D(t)=2\int_0^1 z^5\frac{A(tz)B(tz)^2}{R(tz)^3}\,dz,\qquad p(L-t)=\omega\frac{\sqrt{D(t)}}{A(t)}.$$

Integrate the phase equation with the insulated condition, then check the real equation by differentiating $t^6D(t)$. For necessity, first obtain the cubic zero of $-r'$ at $L$ from the two equations.

## Sources

For the heat equation only: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, §1.4.2, Example 1.4.5, (1.4.10)–(1.4.11), pp. 18–19. The result is derived here.

- Mathlib, [derivative of a primitive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725-L728).
