# Conductivity from one harmonic temperature amplitude

Let $L>0$ and $\omega>0$ be known. On $[0,L]$ consider $c(x)T_t=(p(x)T_x)_x$ with smooth strictly positive conductivity $p$ and heat capacity $c$, both independent of time and temperature. Drive the left end with $T(t,0)=\cos(\omega t)$ and insulate the right end, $p(L)T_x(t,L)=0$. Measure the amplitude $r(x)=|U(x)|$ of the harmonic response $T(t,x)=\operatorname{Re}(e^{i\omega t}U(x))$ at every position, but not its phase. This is the periodic response, not a temperature snapshot during a transient.

**Range.** For every prescribed smooth positive $c$, the possible smooth real amplitude profiles are exactly those satisfying

$$r(0)=1,\quad r>0\ \text{on }[0,L],\quad r'(x)<0\ (0\le x<L),\quad r'(L)=r''(L)=r^{(3)}(L)=0,\quad r^{(4)}(L)>0.$$

**Inverse.** Define $Q(x)=\int_x^L c(y)r(y)^2\,dy$. The unique conductivity and the phase relative to the drive are

$$p(x)=\frac{\omega}{-r'(x)}\sqrt{2\int_x^L\frac{[-r'(y)]Q(y)^2}{r(y)^3}\,dy}\quad (x<L),\qquad p(L)=\omega c(L)\sqrt{\frac{2r(L)}{r^{(4)}(L)}},$$

$$\phi(x)=-\omega\int_0^x\frac{Q(y)}{p(y)r(y)^2}\,dy,\qquad U(x)=r(x)e^{i\phi(x)}.$$

All derivatives at an endpoint are one-sided. If $c$ is unknown, **every** smooth positive choice of $c$ gives exactly one coefficient pair $(p,c)$ with the measured amplitude. This ambiguity is not limited to a common constant rescaling. For fixed $c$, the reconstruction of $p$ is locally Lipschitz from admissible profiles in $C^4[0,L]$ to $C[0,L]$, but need not even be continuous into the single value $p(L)$ in the $C^3$ topology, including at a constant medium.

## Depends on

- [Fick's first law](../../../partial-differential-equations/heat-equation/fick-diffusion/fick-flux.md): the sign convention is that heat flows down the temperature gradient: the rightward conductive flux is $-p T_x$. Insulation prescribes zero flux, not zero temperature. The complex amplitude $U$ is normalized by $U(0)=1$; a known left forcing of different nonzero amplitude and phase can first be divided out.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): inserting the harmonic ansatz gives $(pU')'=i\omega cU$, $U(0)=1$, $(pU')(L)=0$. Start instead with $U(L)=1$, $(pU')(L)=0$ and solve the linear system for $(U,pU')$ backwards; regard complex components as pairs of real ones and extend coefficients continuously off the interval if using a whole-line IVP. The solution is smooth by the equations. It cannot vanish anywhere: if $U(x_0)=0$ at some $x_0<L$, multiply the equation by $\bar U$ on $[x_0,L]$ and integrate by parts. The boundary terms vanish, so $-\int p|U'|^2=i\omega\int c|U|^2$. The imaginary part contradicts $U(L)=1$. Divide this terminal shot by its nonzero value at zero. This gives the normalized solution; uniqueness follows from the same identity applied to a difference with homogeneous left data. If a classical time-periodic solution is used instead of the ansatz, its difference from this response has zero drive. Its energy $\frac12\int cT^2$ has derivative $-\int p T_x^2$ by the boundary conditions, so periodicity forces a spatial constant, identically zero by the left value.
- [Product rule for the diffusion term](deriv-mul-deriv.md): since $U$ never vanishes and $U(0)=1$, write $U=r e^{i\phi}$ on the entire interval with $\phi(0)=0$ (integrate $\operatorname{Im}(U'/U)$). The real and imaginary parts of the spatial equation, using the product rule **before** separating the coefficients, are

$$(p r')'=p r(\phi')^2,\qquad (p r^2\phi')'=\omega c r^2.$$

Both $r'$ and $\phi'$ vanish at $L$ because $U'(L)=0$. Hence $p r^2\phi'=-\omega Q$; it is strictly negative away from the insulated end. Substitution gives $(p r')'=\omega^2 Q^2/(p r^3)>0$ for $x<L$. As $p r'(L)=0$, $r'$ is strictly negative everywhere to its left. Multiplying by $2p r'$ and integrating to $L$ yields $(p r')^2=2\omega^2\int_x^L(-r')Q^2/r^3$. The negative sign of $p r'$ fixes the square-root branch in the inverse.

To determine the vanishing order at $L$, write $t=L-x$ and $r_L=r(L)$. Smoothness gives $Q(L-t)=c(L)r_L^2 t+O(t^2)$ as $t\downarrow0$. Thus $(pr')'(L-t)=\omega^2 c(L)^2r_L t^2/p(L)+O(t^3)$. Integrating once and dividing by $p(L-t)$ gives $-r'(L-t)=\omega^2 c(L)^2r_L t^3/(3p(L)^2)+O(t^4)$. These remainders are for the fixed smooth medium, length and frequency. Comparing Taylor coefficients proves the necessary endpoint conditions and exactly the stated fourth-derivative formula.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): for sufficiency and regularity of the apparent $0/0$ quotient, set $R(t)=r(L-t)$, $A(t)=-r'(L-t)/t^3$ and $B(t)=Q(L-t)/t$. The functions $A,B$ extend smoothly and stay strictly positive on $[0,L]$. Indeed $B(t)=\int_0^1 c(L-tv)R(tv)^2\,dv$, and integration three times using the three vanishing endpoint derivatives gives $A(t)=\frac12\int_0^1(1-v)^2 r^{(4)}(L-tv)\,dv$. In particular $A(0)=r^{(4)}(L)/6>0$; for $t>0$ its positivity follows from $r'<0$, without any sign assumption on $r^{(4)}$ in the interior. The inverse formula becomes

$$p(L-t)=\frac{\omega}{A(t)}\sqrt{2\int_0^1 v^5\,\frac{A(tv)B(tv)^2}{R(tv)^3}\,dv}.$$

This expression defines a smooth positive $p$ through $t=0$, and evaluating it there yields the endpoint formula. Define $\phi$ by the displayed quadrature. At $x<L$, differentiating the squared integral identity and canceling the nonzero $p r'$ gives $(p r')'=\omega^2 Q^2/(p r^3)$. The definition of $\phi$ gives the other real equation, and continuity extends both to $L$. Thus $U=r e^{i\phi}$ solves the original equation and its two boundary conditions. Necessity already forced each reconstruction step. Since the range conditions do not involve $c$, this proves the full ambiguity assertion. In fact for a fixed recovered $p$ one could recover $Q$ from the positive square root of $p r^3(pr')'/\omega^2$, then $c=-Q'/r^2$ in the interior, so distinct capacities cannot even give the same conductivity for this fixed $r$.

For fixed $c$ and fixed admissible $r$, $R,A,B$ have positive minima on the compact interval. On a sufficiently small relative $C^4$ neighborhood they keep common positive lower bounds and finite upper bounds, by their displayed integral representations. Those representations also give sup-norm differences bounded by a constant times the $C^4$ difference of the two profiles. Products, positive powers in denominators and the square root in the regularized formula are Lipschitz on these bounded positive ranges (the integral is bounded below by a positive constant times $\int_0^1v^5dv$). This proves the stated local estimate; its constant may depend on the reference profile, $c,L,\omega$. It is not a uniform global claim about all media.
- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): for the loss of stability take a fixed constant medium with $p=c=1$, and fix $L,\omega>0$. Let $r_0$ be its amplitude. By necessity $r_0(L)>0$, and $A_0(t)=-r_0'(L-t)/t^3$ has a strictly positive minimum. Choose a real smooth cutoff $\chi$ supported in $(-1,1)$ and equal to one near zero. For $0<\delta<L/2$ set

$$r_\delta(L-t)=r_0(L-t)+\eta t^4\chi(t/\delta),\qquad 0\le t\le L,$$

where $\eta>0$ is fixed sufficiently small. The derivative in $t$ of the perturbation is $\eta t^3[4\chi(v)+v\chi'(v)]$, $v=t/\delta$. The bracket is uniformly bounded, so choosing $\eta$ small keeps $A_\delta\ge\min A_0/2$. It also keeps $r_\delta$ positive, and the drive value at $x=0$ is unchanged. At $L$ the first three derivatives still vanish but the fourth is $r_0^{(4)}(L)+24\eta$. Hence these are genuine amplitudes for the *same* $c=1$ by sufficiency. The regularized formula, using the uniform positive bounds for $A_\delta,R_\delta,B_\delta$, gives common upper and lower positive bounds on their conductivities. The perturbation is $\eta\delta^4$ times a fixed smooth compactly supported function of $t/\delta$ on the positive half-axis, so its $C^3$ norm tends to zero. Yet $p_\delta(L)=\omega\sqrt{2r_0(L)/(r_0^{(4)}(L)+24\eta)}$ is independent of $\delta$ and differs from the unperturbed value one. This proves the claimed instability on the actual data range.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.5, (1.4.10)–(1.4.11), printed pp. 18–19, for conductive heat flux and the source-free heat equation with heat capacity. The harmonic experiment, amplitude range, conductivity and phase quadratures, endpoint recovery, capacity ambiguity and stability statements are deductions here.
