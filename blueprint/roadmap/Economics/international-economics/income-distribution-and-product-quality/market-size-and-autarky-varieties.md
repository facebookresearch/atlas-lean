# Market size and the numbers of varieties in autarky

In the setting of the [unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md), with $0 < L < H$, Assumption 1 of the model ($\theta_L < \theta_H$), and fixed break-even sales $x_L, x_H > 0$, functions $\phi_L, \phi_H$ and income distribution $G$, let $(n_L(N), n_H(N))$ be the autarky equilibrium with both segments active for population $N > 0$, and let

$$v_N(y) = n_H(N)^{\theta_H}\phi_H(y) + n_L(N)^{\theta_L}\phi_L(y),$$

the index with which, in the source, the average welfare of consumers with income $y$ increases.

**Theorem.** For $0 < N < N'$:

1. $\dfrac{n_H(N')}{n_H(N)} > \dfrac{N'}{N} > \dfrac{n_L(N')}{n_L(N)} > 1$;
2. $v_{N'}(y) > v_N(y)$ for every income $y$.

**Proof.** *Reduction.* By the proof of the [unique autarky equilibrium](unique-autarky-equilibrium-with-two-qualities.md), $n_L(N) = t(N)N/x_L$ and $n_H(N) = (1 - t(N))N/x_H$, where $t(N) \in (0, 1)$ is the unique zero of $h_N(t) = \mathbb E[r(y; t, N)] - t$, with

$$r(y; t, N) = \frac{1}{1 + \beta_N(t)\,\psi(y)}, \qquad \psi = \frac{\phi_H}{\phi_L} > 0, \qquad \beta_N(t) = \frac{\bigl((1 - t)N/x_H\bigr)^{\theta_H}}{\bigl(tN/x_L\bigr)^{\theta_L}};$$

that proof also shows that $h_N$ is continuous, positive near $0$ and negative near $1$, so by the intermediate value theorem $h_N > 0$ on $(0, t(N))$ and $h_N < 0$ on $(t(N), 1)$.

*Shares.* $\beta_N(t) = \beta_1(t)\,N^{\theta_H - \theta_L}$ with $\theta_H - \theta_L > 0$, so $\beta_{N'}(t) > \beta_N(t)$ and $r(y; t, N') < r(y; t, N)$ for all $t, y$; the expectation of the positive difference is positive, so $h_{N'} < h_N$ on $(0, 1)$. Then $h_N(t(N')) > h_{N'}(t(N')) = 0$, so $t(N') < t(N)$. Hence $n_L(N')/n_L(N) = (t(N')/t(N))(N'/N) < N'/N$ and $n_H(N')/n_H(N) = \bigl((1 - t(N'))/(1 - t(N))\bigr)(N'/N) > N'/N$.

*The low-quality number rises.* Put $u(N) = t(N)N = x_Ln_L(N) \in (0, N)$. For $0 < u < N$ let

$$\Phi(u, N) = N\,\mathbb E[\varrho(y; u, N)] - u, \qquad \varrho(y; u, N) = \frac{1}{1 + b(u, N)\psi(y)}, \qquad b(u, N) = \frac{\bigl((N - u)/x_H\bigr)^{\theta_H}}{(u/x_L)^{\theta_L}}.$$

Since $b(u, N) = \beta_N(u/N)$, $\Phi(u, N) = N\,h_N(u/N)$; so $\Phi(\cdot, N) > 0$ on $(0, u(N))$ and $< 0$ on $(u(N), N)$.

Fix $u$. For $N > u$, $\partial\ln b/\partial N = \theta_H/(N - u)$, so $\partial\varrho/\partial N = -\varrho(1 - \varrho)\,\theta_H/(N - u)$, which is continuous in $N$ and bounded by $\theta_H/(4(N - u))$ uniformly in $y$; by the mean value theorem and dominated convergence, $N \mapsto \mathbb E[\varrho]$ is differentiable on $(u, \infty)$ and

$$\frac{\partial\Phi}{\partial N}(u, N) = \mathbb E[\varrho] - \frac{N\theta_H}{N - u}\,\mathbb E[\varrho(1 - \varrho)].$$

At $u = u(N)$ we have $\mathbb E[\varrho] = t := t(N)$ and, as in the uniqueness step of the autarky page, $\mathbb E[\varrho(1 - \varrho)] = \mathbb E[\varrho] - \mathbb E[\varrho^2] \le t - t^2$; with $N/(N - u) = 1/(1 - t)$ this gives $\partial_N\Phi(u(N), N) \ge t - \theta_Ht = t(1 - \theta_H) > 0$.

So for every $N_0 > 0$ there is $\delta > 0$ with $\Phi(u(N_0), N) > 0$ for $N \in (N_0, N_0 + \delta)$ and $\Phi(u(N_0), N) < 0$ for $N \in (N_0 - \delta, N_0)$ (with $N_0 - \delta > u(N_0)$). By the sign pattern of $\Phi(\cdot, N)$, $u(N) > u(N_0)$ on $(N_0, N_0 + \delta)$ and $u(N) < u(N_0)$ on $(N_0 - \delta, N_0)$.

This local property makes $u$ strictly increasing. Let $0 < a < b$ and let $S$ be the set of $s \in (a, b]$ with $u(s') > u(a)$ for all $s' \in (a, s]$; $S$ is nonempty by the local property at $a$; let $s^* = \sup S$. Every $s' \in (a, s^*)$ lies below some element of $S$, so $u(s') > u(a)$; by the local property at $s^*$ some such $s'$ has $u(s') < u(s^*)$, so $u(s^*) > u(a)$ and $s^* \in S$. If $s^* < b$, the local property at $s^*$ puts $s^* + \epsilon$ in $S$ for small $\epsilon > 0$, contradicting $s^* = \sup S$. So $s^* = b$ and $u(b) > u(a)$. Hence $n_L(N') = u(N')/x_L > u(N)/x_L = n_L(N)$, which completes part 1.

(2) By part 1, $n_L(N') > n_L(N)$ and $n_H(N') > n_H(N)$; since $\theta_q > 0$ and $\phi_q > 0$, $v_{N'}(y) > v_N(y)$ for every $y$.

## Depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section III, p. 733 (growth in $N$ gives $\hat n_H > \hat N > \hat n_L$, and "even the number of low-quality varieties must rise in response to market growth ($\hat n_L > 0$)"), with the derivation in Appendix B.1, p. 759; the welfare index (12) on p. 734 and the welfare discussion of population growth on pp. 734–735 (a scale effect that benefits all income groups; the poorest "will also benefit from the expansion in variety in both quality segments"). The source states local comparative statics in proportional changes; the page proves the comparison for any two sizes. Part 2 is derived here from part 1 and is stated for the index $v_N$, not for welfare itself. Read in the published version.
