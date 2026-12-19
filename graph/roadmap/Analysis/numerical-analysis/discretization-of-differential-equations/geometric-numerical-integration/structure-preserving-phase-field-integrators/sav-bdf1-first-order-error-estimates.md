# First-order error estimates for the SAV-BDF1 scheme

For $L^2$ and $H^{-1}$ gradient flows with a nonlinearity of controlled polynomial growth and a sufficiently regular exact solution, the first-order SAV scheme has errors of order $\Delta t$ in $u$ (in the energy seminorm) and in the scalar auxiliary variable, without a global Lipschitz condition on the nonlinearity.

**Setting.** Take $d \in \{1, 2, 3\}$, the domain $\Omega$, $\lambda \ge 0$, $F \in C^3(\mathbb{R})$, $g = F'$, the nonlinear energy $E_1[v] = \int_\Omega F(v)\,dx \ge C_0 > 0$, the $L^2$ flow $u_t = -\mu$ and the $H^{-1}$ flow $u_t = \Delta \mu$ with $\mu = -\Delta u + \lambda u + g(u)$ and their boundary conditions, the growth conditions (G1) and (G2) on $g$ (each assumed only where named below), the conditions on $\lambda$ and on $u^0$, and the SAV-BDF1 iterates $(u^n, r^n)$ for a time step $\Delta t > 0$, started from $u^0$ and $r^0 = \sqrt{E_1[u^0]}$, all as in [Uniform $H^1$ and $H^2$ bounds for the SAV-BDF1 scheme](sav-bdf1-uniform-h1-and-h2-bounds.md). Let $T > 0$, let $u$ be the solution of the flow on $[0, T]$ with $u(0) = u^0$, let $r(t) = \sqrt{E_1[u(t)]}$ be the scalar auxiliary variable of [the SAV reformulation](scalar-auxiliary-variable-sav-reformulation.md) (the shifted $E_1$ here playing the role of $E_1 + C_0$ there), and set $t^n = n\Delta t$,

$$
e^n = u^n - u(t^n), \qquad s^n = r^n - r(t^n).
$$

Write $\|\cdot\|$ for the $L^2(\Omega)$ norm, $\|\cdot\|_{H^{-1}}$ for the norm of the dual space of $H^1(\Omega)$, and $L^q(0, T; X)$ for the $L^q$ space on $(0, T)$ with values in $X$.

**(1) $H^{-1}$ gradient flow.** Assume that $g$ satisfies (G1) and (G2), that $u^0 \in H^4(\Omega)$ (then the solution $u$ exists and is unique in $C([0, T]; H^2) \cap L^2(0, T; H^4)$), and that

$$
u \in L^\infty(0, T; W^{1,\infty}), \qquad u_t \in L^\infty(0, T; H^{-1}) \cap L^2(0, T; H^1), \qquad u_{tt} \in L^2(0, T; H^{-1}).
$$

Then there is a constant $C$, depending on $T$, $u^0$, $\Omega$, $\|u\|_{L^\infty(0, T; W^{1,\infty})}$ and $\|u_t\|_{L^\infty(0, T; H^{-1})}$, such that for every $\Delta t > 0$ with $C\Delta t < 1$ and every integer $n \ge 0$ with $n\Delta t \le T$,

$$
\frac{1}{2}\|\nabla e^n\|^2 + \frac{\lambda}{2}\|e^n\|^2 + (s^n)^2 \le C \exp\Bigl(\frac{t^n}{1 - C\Delta t}\Bigr)\, \Delta t^2 \int_0^{t^n} \Bigl(\|u_{tt}(s)\|_{H^{-1}}^2 + \|u_t(s)\|_{H^1}^2\Bigr)\,ds .
$$

**(2) $L^2$ gradient flow with periodic or Neumann conditions.** Assume that $g$ satisfies (G1), that $u^0 \in H^3(\Omega)$ (then the solution $u$ exists and is unique in $C([0, T]; H^2) \cap L^2(0, T; H^3)$), and that

$$
u_t \in L^\infty(0, T; L^2) \cap L^2(0, T; L^4), \qquad u_{tt} \in L^2(0, T; L^2).
$$

Then there is a constant $C$, depending on $T$, $u^0$, $\Omega$ and $\|u_t\|_{L^\infty(0, T; L^2)}$, such that for every $\Delta t > 0$ with $C\Delta t < 1$ and every integer $n \ge 0$ with $n\Delta t \le T$,

$$
\frac{1}{2}\|\nabla e^n\|^2 + \frac{\lambda}{2}\|e^n\|^2 + (s^n)^2 \le C \exp\Bigl(\frac{t^n}{1 - C\Delta t}\Bigr)\, \Delta t^2 \int_0^{t^n} \Bigl(\|u_{tt}(s)\|^2 + \|u_t(s)\|_{L^4}^2\Bigr)\,ds .
$$

At $n = 0$ both sides of each estimate are $0$. The source writes both bounds with the factor $(1 - C\Delta t)^{-1}$ and does not name a step-size condition; the condition $C\Delta t < 1$, under which that factor is positive, is this page's reading. For $C\Delta t \le \frac{1}{2}$ (derived here; any fixed bound below $1$ works the same way) the exponential factor is at most $e^{2T}$, so the right side of each estimate is at most $K\Delta t^2$, where $K$ is $Ce^{2T}$ times the time integral over $(0, T)$, independent of $\Delta t$ and $n$; hence

$$
\|\nabla e^n\| + \sqrt{\lambda}\,\|e^n\| + |s^n| \le 4\sqrt{K}\,\Delta t .
$$

The estimates control only these quantities: when $\lambda = 0$ they bound $\nabla e^n$ and $s^n$ but not the mean value of $e^n$, so they are first-order bounds in the energy seminorm and for the auxiliary variable, not in the full $H^1$ norm.

## Depends on

- [Uniform $H^1$ and $H^2$ bounds for the SAV-BDF1 scheme](sav-bdf1-uniform-h1-and-h2-bounds.md)
- [SAV-BDF1 unconditional modified energy stability](sav-bdf1-unconditional-energy-stability.md)
- [Scalar Auxiliary Variable (SAV) reformulation of gradient flows](scalar-auxiliary-variable-sav-reformulation.md)

## Proof depends on

- [Uniform $H^1$ and $H^2$ bounds for the SAV-BDF1 scheme](sav-bdf1-uniform-h1-and-h2-bounds.md)
- [SAV-BDF1 unconditional modified energy stability](sav-bdf1-unconditional-energy-stability.md)
- A discrete Gronwall inequality (A. Quarteroni and A. Valli, *Numerical Approximation of Partial Differential Equations*, Springer, 2008, p. 15 (not read; unverified), cited by the source).

## Remarks

The source's claims beyond the statement above. The existence and uniqueness of $u$ quoted in (1) and (2) are Proposition 2.2(ii) (recalled from Temam's monograph) and Theorem 2.6 of the source. The source notes that for $E_1[u] = \int_\Omega \alpha(1 - u^2)^2\,dx$ the two flows are the Allen–Cahn and Cahn–Hilliard equations (Section 1); for the quartic potential with homogeneous Neumann conditions, [Energy dissipation, mass conservation, and well-posedness of Allen–Cahn and Cahn–Hilliard equations](../../../../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/diffusive-energy/phase-field-gradient-flows/allen-cahn-and-cahn-hilliard-energy-dissipation.md) states their well-posedness. The source proves (1) (Theorem 4.1) by an energy argument on the error equations: the uniform $H^2$ bounds on $u(t)$ and $u^n$ bound $g$, $g'$ and $g''$ along both, which bounds the difference of $\nabla g(u^n)/\sqrt{E_1[u^n]}$ and $\nabla g(u(t^n))/\sqrt{E_1[u(t^n)]}$ by $C(\|\nabla e^n\| + \|e^n\|)$ ((4.16)–(4.19)), and the discrete Gronwall inequality closes the argument. It states (2) (Theorem 4.2) with the remark that the proof is essentially the same, also for homogeneous Dirichlet conditions, which this page leaves out together with the corresponding $H^2$ bound. For the second-order SAV Crank–Nicolson scheme with extrapolation $\bar u = \frac{1}{2}(3u^n - u^{n-1})$ applied to the $H^{-1}$ flow, it states without proof a bound with the same left side as (1), with $\Delta t^4$ in place of $\Delta t^2$ and the integrand $\|u_t\|_{H^1}^2 + \|u_{ttt}\|_{H^{-1}}^2 + \|u_{tt}\|_{H^3}^2$, under the assumptions of (1) together with $u_{tt} \in L^2(0, T; H^3)$ and $u_{ttt} \in L^2(0, T; H^{-1})$; it does not say how the first step, which needs $u^{-1}$, is computed (Section 5.1, Theorem 5.1). It adds that similar results hold for this scheme applied to the $L^2$ flow and that error estimates for the second-order SAV-BDF2 scheme follow by a similar procedure, without stating them (Section 5.1).

## Sources

- [J. Shen and J. Xu, *Convergence and Error Analysis for the Scalar Auxiliary Variable (SAV) Schemes to Gradient Flows*, SIAM J. Numer. Anal. 56(5) (2018), 2895–2912](https://doi.org/10.1137/17m1159968), Section 2 (Proposition 2.2, Theorem 2.6), Section 4 (Theorems 4.1 and 4.2), Section 5.1 (Theorem 5.1).
