# Conductivity from one harmonic temperature amplitude

Let $L>0$ and $\omega>0$ be known. On $[0,L]$ consider $c(x)T_t=(p(x)T_x)_x$ with smooth strictly positive conductivity $p$ and heat capacity $c$, both independent of time and temperature. Drive the left end with $T(t,0)=\cos(\omega t)$ and insulate the right end, $p(L)T_x(t,L)=0$. Measure the amplitude $r(x)=|U(x)|$ of the harmonic response $T(t,x)=\operatorname{Re}(e^{i\omega t}U(x))$ at every position, but not its phase. This is the periodic response, not a temperature snapshot during a transient.

**Range.** For every prescribed smooth positive $c$, the possible smooth real amplitude profiles are exactly those satisfying

$$r(0)=1,\quad r>0\ \text{on }[0,L],\quad r'(x)<0\ (0\le x<L),\quad r'(L)=r''(L)=r^{(3)}(L)=0,\quad r^{(4)}(L)>0.$$

**Inverse.** Define $Q(x)=\int_x^L c(y)r(y)^2\,dy$. The unique conductivity and the phase relative to the drive are

$$p(x)=\frac{\omega}{-r'(x)}\sqrt{2\int_x^L\frac{[-r'(y)]Q(y)^2}{r(y)^3}\,dy}\quad (x<L),\qquad p(L)=\omega c(L)\sqrt{\frac{2r(L)}{r^{(4)}(L)}},$$

$$\phi(x)=-\omega\int_0^x\frac{Q(y)}{p(y)r(y)^2}\,dy,\qquad U(x)=r(x)e^{i\phi(x)}.$$

All derivatives at an endpoint are one-sided. If $c$ is unknown, **every** smooth positive choice of $c$ gives exactly one coefficient pair $(p,c)$ with the measured amplitude. This ambiguity is not limited to a common constant rescaling. For fixed $c$, the reconstruction of $p$ is locally Lipschitz from admissible profiles in $C^4[0,L]$ to $C[0,L]$, but need not even be continuous into the single value $p(L)$ in the $C^3$ topology, including at a constant medium.

## Depends on

- [Fick's first law](../../../partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/fick-flux.md): only for the sign convention of the conductive flux, $-pT_x$ here; the balance used is the variable-coefficient one stated above.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): existence and uniqueness of the complex amplitude $U$.
- [Product rule for the diffusion term](deriv-mul-deriv.md): splitting the amplitude equation into equations for $r$ and $\phi$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the integral forms behind the quadratures and the endpoint formula.
- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): a smooth cutoff for the instability example.

## Expansion

A good expansion links:

- A page defining the harmonic (time-periodic) response of the variable-coefficient heat equation $c(x)T_t=(p(x)T_x)_x$ on an interval with a harmonic drive at one end and an insulated other end (the heat equation with heat capacity as in Ivrii, §1.4.2, Example 1.4.5, (1.4.10)–(1.4.11), printed pp. 18–19).
- Existence, uniqueness and nonvanishing of the complex amplitude $U$ solving $(pU')'=i\omega cU$, $U(0)=1$, $U'(L)=0$.
- The polar form $U=re^{i\phi}$ of a smooth nowhere-zero complex function on an interval, with smooth $r>0$ and $\phi$.
- The amplitude and phase equations $(pr')'=pr(\phi')^2$ and $(pr^2\phi')'=\omega cr^2$.
- Taylor's formula with integral remainder for a smooth function on an interval, with one-sided derivatives at the endpoint.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.5, (1.4.10)–(1.4.11), printed pp. 18–19, for conductive heat flux and the source-free heat equation with heat capacity. The main result is derived here.
