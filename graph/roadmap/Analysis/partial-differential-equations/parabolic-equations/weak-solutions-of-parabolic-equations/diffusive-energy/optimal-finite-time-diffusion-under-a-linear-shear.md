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

- [Fourier series of a square-integrable function converge in L²](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Local smooth approximation of Sobolev functions by mollification](../../../../function-spaces/sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Parseval's identity on the circle](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Expansion

A good expansion links pages for:

- The shear-dependent Fourier multiplier and its exact norm at a fixed time.
- The fixed-endpoint variational problem for the shear primitive at a prescribed energy.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=194), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.1, Theorem 5.2.2(iii) and Theorem 5.2.3(iii)–(iv), printed pp. 184–186, for the unitary Fourier convention and the transform rules for differentiation and multiplication by the spatial coordinate. Showing that the Fourier transform and its adjoint compose to the identity in either order is posed as an exercise in Problem 1(a) of Chapter 5, printed p. 195. The main result is derived here.
