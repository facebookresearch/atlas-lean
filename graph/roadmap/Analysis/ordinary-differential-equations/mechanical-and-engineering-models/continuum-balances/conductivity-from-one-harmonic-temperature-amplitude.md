# Conductivity from one harmonic temperature amplitude

Let $L>0$ and $\omega>0$ be known. On $[0,L]$ consider $c(x)T_t=(p(x)T_x)_x$ with smooth strictly positive conductivity $p$ and heat capacity $c$, both independent of time and temperature. Drive the left end with $T(t,0)=\cos(\omega t)$ and insulate the right end, $p(L)T_x(t,L)=0$. Measure the amplitude $r(x)=|U(x)|$ of the harmonic response $T(t,x)=\operatorname{Re}(e^{i\omega t}U(x))$ at every position, but not its phase. This is the periodic response, not a temperature snapshot during a transient.

For fixed smooth positive $c$, suppose $r$ is a realizable amplitude. Define $Q(x)=\int_x^L c(y)r(y)^2\,dy$. The unique conductivity and the phase relative to the drive are

$$p(x)=\frac{\omega}{-r'(x)}\sqrt{2\int_x^L\frac{[-r'(y)]Q(y)^2}{r(y)^3}\,dy}\quad (x<L),\qquad p(L)=\omega c(L)\sqrt{\frac{2r(L)}{r^{(4)}(L)}},$$

$$\phi(x)=-\omega\int_0^x\frac{Q(y)}{p(y)r(y)^2}\,dy,\qquad U(x)=r(x)e^{i\phi(x)}.$$

All derivatives at an endpoint are one-sided. Normalize the smooth phase by $\phi(0)=0$.

## Depends on

- [Fick's first law](../../../partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/fick-flux.md): only for the sign convention of the conductive flux, $-pT_x$ here; the balance used is the variable-coefficient one stated above.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): existence and uniqueness of the complex amplitude $U$.
- [Product rule for the diffusion term](deriv-mul-deriv.md): splitting the amplitude equation into equations for $r$ and $\phi$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the integral forms behind the quadratures and the endpoint formula.
- [Amplitude and phase equations for harmonic heat flow](amplitude-and-phase-equations-for-harmonic-heat-flow.md)
- [Range of harmonic temperature amplitudes](range-of-harmonic-temperature-amplitudes.md)
- [Taylor expansion from one endpoint of a segment to the other](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-expansion-with-integral-remainder-along-a/taylor-expansion-from-one-endpoint-of-a-segment.md): use the one-sided formula at the insulated end, by a limit from interior segments.

## Expansion

Check the heat balance and flux sign against the cited example. Integrate the imaginary equation from the insulated end to find $pr^2\phi'=-\omega Q$. Multiply the real equation by $2pr'$ to recover $(pr')^2$ by integration. Use the strict sign of $r'$ on $[0,L)$ and take the limit at $L$ using the range calculation.

## Related topics

- [Ambiguity with unknown heat capacity](ambiguity-with-unknown-heat-capacity.md)
- [Local stability of conductivity from harmonic amplitudes](local-stability-of-conductivity-from-harmonic-amplitudes.md)
- [Instability of conductivity at the insulated end](instability-of-conductivity-at-the-insulated-end.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.5, (1.4.10)–(1.4.11), printed pp. 18–19, for conductive heat flux and the source-free heat equation with heat capacity. The main result is derived here.
