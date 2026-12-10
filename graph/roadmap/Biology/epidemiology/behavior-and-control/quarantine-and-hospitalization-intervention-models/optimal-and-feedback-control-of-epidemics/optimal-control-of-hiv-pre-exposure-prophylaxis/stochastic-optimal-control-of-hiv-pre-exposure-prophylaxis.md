# Stochastic optimal control of HIV pre-exposure prophylaxis

**Setting.** On a filtered probability space carrying a Brownian motion $B$, susceptibles $S$, HIV-infected individuals without AIDS symptoms $I$, individuals in the chronic stage $C$, individuals with AIDS clinical symptoms $A$ and PrEP users $E$ evolve by

$$dS = \big[\Lambda - \beta\,\Phi\,S - (\mu + \psi + u)\,S + \theta E\big]dt - \sigma\,\Phi\,S\,dB, \qquad dI = \big[\beta\,\Phi\,S - \xi_3 I + \alpha A + \omega C\big]dt + \sigma\,\Phi\,S\,dB,$$

$$dC = [\phi I - \xi_2 C]\,dt, \qquad dA = [\rho I - \xi_1 A]\,dt, \qquad dE = [\psi S + u S - \xi_4 E]\,dt,$$

with force of infection $\Phi = I + \eta_C C + \eta_A A$, $\xi_1 = \alpha + \mu + d$, $\xi_2 = \omega + \mu$, $\xi_3 = \rho + \phi + \mu$, $\xi_4 = \mu + \theta$, and an adapted control $u(t) \in [0,1]$, the additional fraction of susceptibles put on PrEP. The cost is

$$J(u) = \mathbb{E}\Big[\int_0^T \big(w_1 I(t) + w_2\,u(t)^2\big)\,dt\Big], \qquad w_1, w_2 > 0.$$

**Theorem.**
1. (Well-posedness.) For every positive initial state the controlled system has a unique global solution that stays in $\mathbb{R}^5_{+}$ almost surely, and the total population satisfies $\limsup_{t\to\infty} N(t) \le \Lambda/\mu$, with $N(t) \le \Lambda/\mu$ for all $t$ if $N(0) \le \Lambda/\mu$ (since $dN = (\Lambda - \mu N - dA)\,dt$, the limit need not be $\Lambda/\mu$ when $d > 0$).
2. (Optimal PrEP rate.) The optimal control is

$$\hat u(t) = \min\Big\{\max\Big\{0,\ \frac{S(t)\,\big(p_1(t) - p_5(t)\big)}{2 w_2}\Big\},\ 1\Big\},$$

where $\mathbf p = (p_1,\dots,p_5)$ and $\mathbf q = (q_1,\dots,q_5)$, the adjoints of $(S, I, C, A, E)$, form the unique adapted solution of the linear adjoint BSDE system $d\mathbf p = -\nabla_x \mathcal H\,dt + \mathbf q\,dB$, $\mathbf p(T) = 0$ (the source's (4.4)–(4.5)) for the Hamiltonian $\mathcal H = w_1 I + w_2 u^2 + b \cdot \mathbf p + g \cdot \mathbf q$, in which $b$ is the drift and $g = (-\sigma\Phi S,\ \sigma\Phi S,\ 0,\ 0,\ 0)$ the diffusion coefficient of the state system. Along the optimal pair this system reads

$$
\begin{aligned}
dp_1 &= \big[(\beta\Phi + \mu + \psi + \hat u)\,p_1 - \beta\Phi\,p_2 - (\psi + \hat u)\,p_5 + \sigma\Phi\,(q_1 - q_2)\big]\,dt + q_1\,dB,\\
dp_2 &= \big[-w_1 + \beta S\,(p_1 - p_2) + \xi_3\,p_2 - \phi\,p_3 - \rho\,p_4 + \sigma S\,(q_1 - q_2)\big]\,dt + q_2\,dB,\\
dp_3 &= \big[\beta\eta_C S\,(p_1 - p_2) - \omega\,p_2 + \xi_2\,p_3 + \sigma\eta_C S\,(q_1 - q_2)\big]\,dt + q_3\,dB,\\
dp_4 &= \big[\beta\eta_A S\,(p_1 - p_2) - \alpha\,p_2 + \xi_1\,p_4 + \sigma\eta_A S\,(q_1 - q_2)\big]\,dt + q_4\,dB,\\
dp_5 &= \big[-\theta\,p_1 + \xi_4\,p_5\big]\,dt + q_5\,dB, \qquad p_i(T) = 0 \quad (i = 1,\dots,5).
\end{aligned}
$$

(The source's (4.5) prints the $p_1$ term of $dp_4$ as $-\beta x_1\eta_A p_1$; differentiating $\mathcal H$ in $A$ gives $+\beta\eta_A S\,p_1$, the analogue of the $dp_3$ line. Its matrix form (4.2) also omits $\theta E$ from the drift of $S$, which (4.5) keeps through $-\theta p_1$ in $dp_5$. The formula for $\hat u$ uses only $\partial_u \mathcal H = 2w_2 u - S\,(p_1 - p_5)$ and is unaffected by either slip.)
3. (Budget constraints by Lagrange multipliers.) For a constraint $\mathbb{E}\big[\int_0^T M(t,X,u)\,dt\big] = 0$ (Type I) or $\int_0^T M(t,X,u)\,dt = 0$ almost surely (Type II), suppose the penalised unconstrained problem with multiplier $\lambda \in \mathbb{R}$ (Type I) or random multiplier $\mu$ (Type II) is solvable by $u^\ast_\lambda$. If some $\lambda_0$ makes $u^\ast_{\lambda_0}$ satisfy the constraint, then $u^\ast_{\lambda_0}$ solves the constrained problem; for an inequality constraint $\mathbb{E}\big[\int_0^T M\,dt\big] \le 0$ (respectively $\int_0^T M\,dt \le 0$ almost surely) the same holds when $\lambda_0 \ge 0$ (respectively $\mu_0 \ge 0$ almost surely) and $u^\ast_{\lambda_0}$ attains the constraint with equality.

## Expansion

Positivity and global existence follow from a Lyapunov argument on $\sum \log$ of the components, as for the uncontrolled stochastic HIV/PrEP model, because $u \in [0,1]$ enters only as a bounded extra removal rate from $S$ to $E$. The $u$-dependent part of the Hamiltonian $\mathcal H$ of item 2 is $w_2 u^2 - u\,S\,(p_1 - p_5)$, a convex parabola; minimising it over $[0,1]$ gives the clipped formula, which reads as "put more people on PrEP when the shadow value of a susceptible exceeds that of a PrEP user, scaled by the number of susceptibles". The Lagrange theorems are the stochastic analogue of weak duality: if the penalised optimum happens to be feasible, no feasible control can beat it, since it beats every control on the penalised objective and the penalty vanishes on the feasible set. A budget such as $S(t)u(t) \le \mathcal{V}$ is handled this way after relaxing it to an expected or pathwise integral constraint.

## Sources

- Jasmina Ɖorđević, Kristina Rognlien Dahl, "Stochastic optimal control of pre-exposure prophylaxis for HIV infection for a jump model", Journal of Mathematical Biology 89 (2024), 55, <https://doi.org/10.1007/s00285-024-02151-3>. Published version of arXiv:2009.03594, cited next; locators there refer to the arXiv version.
- Kristina Rognlien Dahl, Jasmina Djordjević, "Stochastic optimal control of pre-exposure prophylaxis for HIV infection", arXiv:2009.03594 (2020), Section 2 (SDE system, Theorem 2.1), Section 3 (cost functional), Theorem 4.2 with the adjoint BSDE system, and Theorems 5.2, 5.4, 5.5 and 5.6, <https://doi.org/10.48550/arXiv.2009.03594>.
