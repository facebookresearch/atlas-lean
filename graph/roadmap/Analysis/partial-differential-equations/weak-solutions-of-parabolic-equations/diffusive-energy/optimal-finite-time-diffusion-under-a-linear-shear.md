# Optimal finite-time diffusion under a linear shear

Fix $T,\kappa>0$. On $(\mathbb R/2\pi\mathbb Z)_x\times\mathbb R_y$ with measure $dx\,dy/(2\pi)$ consider

$$
 u_t+a(t)y u_x=\kappa (u_{xx}+u_{yy}),\qquad u(0)=f,
$$

where $a\in L^2(0,T;\mathbb R)$. Restrict to $L^2$ data with zero $x$-mean for almost every $y$. Let $S_a(T)$ take such data to the terminal value of the solution continuous in time in $L^2$ and satisfying the PDE in distributions. Put

$$
 A(t)=\int_0^t a(s)\,ds,\qquad \bar A=T^{-1}\int_0^T A(s)\,ds,\qquad J=\int_0^T(A(s)-\bar A)^2ds.
$$

Then the **exact operator norm** is $\|S_a(T)\|=\exp[-\kappa(T+J)]$. It is approached by frequency packets, but no nonzero datum attains it.

Prescribe a net shear $M\in\mathbb R$ and a budget $E\ge0$, meaning $A(T)=M$ and $\int_0^T a^2\le E$. The smallest possible terminal norm over feasible shears is $\exp[-\kappa(T+J_*)]$, where $J_*$ and **all** minimizing shears are as follows. For the formulas use the centered primitive on the unit interval, $H(s)=A(Ts)-\bar A$, so $a(t)=H'(t/T)/T$ almost everywhere.

- If $TE<M^2$ no shear is feasible. If $TE=M^2$, the unique feasible shear is $a=M/T$ and $J_*=TM^2/12$.
- If $M=0$ and $E>0$, then $J_*=T^2E/(4\pi^2)$. The optimizers are exactly $H(s)=c_1\cos(2\pi s)+c_2\sin(2\pi s)$ with $2\pi^2(c_1^2+c_2^2)=TE$.
- If $M\ne0$ and $TE>M^2$, there is a unique $q\in(0,2\pi)$ such that

$$
 TE=\frac{M^2 q^2}{8\sin^2(q/2)}\left(1+\frac{\sin q}{q}\right).
$$

The unique optimal centered primitive and its value are

$$
 H_*(s)=\frac{M\sin(q(s-1/2))}{2\sin(q/2)},\qquad
 J_*=\frac{TM^2}{8\sin^2(q/2)}\left(1-\frac{\sin q}{q}\right).
$$

The optimal *shear* exists in every feasible case, even though the worst-case initial *datum* for that shear does not.

## Depends on

- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): expand in $e^{inx}$ with probability arclength in $x$, then use the unitary angular-frequency Fourier transform in $y$. Write $\widehat f_n(\eta)$ for the resulting coefficients. Their squared $L^2(d\eta)$ norms sum to $\|f\|_2^2$, and the omitted $n=0$ coefficient characterizes the zero-$x$-mean subspace.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the accumulated shear $A$ is absolutely continuous with $A'=a$ almost everywhere and $A(0)=0$. The net displacement is an endpoint constraint on this primitive, not a prescribed mean value of $A$.

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): use the angular convention $(2\pi)^{-1/2}\int e^{-iy\eta}f(y)dy$, which rescales the ordinary-frequency convention without changing Plancherel. On one mode the transformed equation is

$$
 \partial_t\widehat u_n-n a(t)\partial_\eta\widehat u_n=-\kappa(n^2+\eta^2)\widehat u_n.
$$

Indeed $\partial_x$ multiplies by $in$, and multiplication by $y$ transforms to $i\partial_\eta$. Along the characteristic with initial frequency $\xi$ define $G_n(t,\xi)=\widehat u_n(t,\xi-nA(t))$. The transport derivative then cancels. Solving the scalar ODE gives

$$
 G_n(t,\xi)=\exp\!\left[-\kappa\int_0^t\big(n^2+(\xi-nA(s))^2\big)ds\right]\widehat f_n(\xi).
$$

For finitely many modes with smooth compactly supported frequency data, this formula and the chain rule for absolutely continuous functions verify the transformed equation almost everywhere in time. The frequency translation is unitary and the multiplier has modulus at most one. By density the formula extends contractively to every initial datum, uniformly in time for approximations in $L^2$. It gives a continuous $L^2$ solution: for the dense data continuity follows by the integral formula and continuity of the translations, and uniform limits preserve it. To pass the equation to the limit, test in physical variables with smooth spatially compact tests: $y$ is bounded on their support and $a\in L^1(0,T)$, so all pairings converge.
- [Local smooth approximation of Sobolev functions by mollification](../../../function-spaces/sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md): the characteristic formula also gives uniqueness in the stated class. For an $L^2$-continuous distributional solution, one can transform a fixed circle mode as a distribution in $y$: spatial Schwartz tests are permissible by cutting off at large $|y|$, since each test and the derivatives needed here still have square-integrable tails after multiplication by $y$. In the transformed weak equation test with $\psi(t,\eta+nA(t))$ for any smooth compactly supported $\psi$ in the open time strip and in frequency. This time dependence is legitimate: on the compact time support mollify $A$ to $A_l$, with $A_l\to A$ uniformly by continuity and $A_l'\to a$ in $L^1$ by local Sobolev approximation. All shifted tests have support in one bounded frequency range. Their frequency derivatives converge uniformly and their time derivatives converge in $L^1_t L^2_\eta$, by the chain rule and bounded smooth derivatives of $\psi$. Thus the cancellation passes to the limit. Changing variables gives $\partial_t G_n=-\kappa(n^2+(\xi-nA)^2)G_n$ in distributions. On each compact frequency interval the coefficient is bounded and continuous in time, so integrating this equation in time and multiplying by its scalar integrating factor gives the displayed solution with the initial trace $\widehat f_n$. Translation is strongly continuous in $L^2$ (first for smooth compactly supported functions and then by approximation), hence the shifted initial trace is the original one. All modes are fixed.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): at $t=T$, complete the square in the real exponent before taking the operator norm:

$$
 \int_0^T\big(n^2+(\xi-nA(t))^2\big)dt=n^2(T+J)+T(\xi-n\bar A)^2.
$$

Since $|n|\ge1$, this bounds the norm by the asserted exponential. Equality for a nonzero datum would require its transform to be supported on the two points $n=\pm1$, $\xi=n\bar A$ in their respective real frequency lines; these have zero measure. Conversely take the single mode $n=1$ with transform $(2h)^{-1/2}\mathbf1_{[\bar A-h,\bar A+h]}$, $h>0$. The inverse unitary transform (the adjoint) gives unit initial data. In its squared terminal norm the extra multiplier $e^{-2\kappa T(\xi-\bar A)^2}$ has average tending to one, by rescaling the interval and dominated convergence. Thus these packets approach the bound. For real data take conjugate paired packets at $n=\pm1$ and divide by $\sqrt2$; the norm is the same.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): Cauchy–Schwarz gives $M^2\le T\int_0^T a^2$, with equality exactly for a constant shear almost everywhere. At the boundary $A(t)=Mt/T$ gives the claimed centered square integral. Above the boundary, minimizing the exponential is equivalent to maximizing $J$. In the unit time variable $s$, the admissible $H$ are exactly the real absolutely continuous functions with zero integral, $H(1)-H(0)=M$ and $\int_0^1 |H'|^2\le TE$. Indeed $A(t)=H(t/T)-H(0)$ is the inverse correspondence, and $J=T\int_0^1 |H|^2$.
- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): for a zero-mean $h$ in this unit-interval energy space with $h(1)=h(0)$, integration by parts gives derivative coefficients $2\pi i l\,\widehat h_l$. Parseval therefore yields $\int |h'|^2\ge 4\pi^2\int |h|^2$, with equality exactly for the real first-harmonic span (including zero). This proves the zero-net case: at positive budget equality requires both this span and saturation of the energy budget, giving exactly the displayed coefficient condition.

For $M\ne0$, the proposed $H_*$ has mean zero and endpoint difference $M$. Integrating cosine squared gives the displayed budget equation for its derivative; integrating sine squared gives $J_*$. The right side of the budget equation is continuous for $0<q<2\pi$, tends to $M^2$ at zero, and tends to infinity at $2\pi$. Thus some $q$ exists whenever $TE>M^2$. It remains to prove global optimality and uniqueness, not just stationarity.

For any feasible $H$, set $h=H-H_*$. This difference has equal endpoint values and zero mean. Since $H_*''=-q^2H_*$ and $H_*'(1)=H_*'(0)$, integration by parts gives $\int H_*'h'=q^2\int H_*h$ without a boundary term. The energy inequality $\int |H_*'+h'|^2\le\int |H_*'|^2$ implies

$$
 \int_0^1 (|H|^2-|H_*|^2)\,ds
 \le \int_0^1 |h|^2 ds-q^{-2}\int_0^1|h'|^2 ds
 \le (1-4\pi^2/q^2)\int_0^1 |h|^2ds.
$$

This is strictly negative unless $h=0$, proving the asserted unique global optimizer. If two parameters in $(0,2\pi)$ solved the budget equation, both corresponding functions would be this same optimizer; their ODEs would force that nonzero function to vanish unless the two positive parameters agreed. This proves uniqueness of $q$ as well.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=194), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.1, Theorem 5.2.2(iii) and Theorem 5.2.3(iii)–(iv), printed pp. 184–186, for the unitary Fourier convention and the transform rules for differentiation and multiplication by the spatial coordinate. Showing that the Fourier transform and its adjoint compose to the identity in either order is posed as an exercise in Problem 1(a) of Chapter 5, printed p. 195. The terminal norm, its nonattainment and approximating packets, and the optimal protocols under net and energy constraints are deductions here.
