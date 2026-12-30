# Dissipative contact process: oscillator limit

This page concerns the mean-field dissipative contact process started at its endemic equilibrium, when the infection and dissipation rates grow with the population size $N$. It asks what limit the rescaled fluctuations of the infected fraction and of the mean infectivity have.

**Model.** Each of $N$ individuals has an infectivity level $x_i(t) \in [0, 1]$, with $x_i = 0$ meaning healthy. A healthy individual becomes infected, jumping to $x_i = 1$, at rate $\lambda_N v_N(t)$, where $v_N = \frac1N\sum_j x_j$ is the mean infectivity; while infected, its infectivity decays deterministically, $\dot x_i = -\alpha_N x_i$ (dissipation); and it recovers, jumping to $0$, at rate $r$. Here $r > 0$ is fixed, and the rates $\lambda_N, \alpha_N > 0$ depend on $N$. Let $m_N = \frac1N\#\{i : x_i > 0\}$ be the infected fraction.

**Endemic equilibrium.** When $r + \alpha_N < \lambda_N$, the endemic equilibrium for the parameters $(\lambda_N, \alpha_N)$ is the nonzero fixed point of the mean-field ODE $\dot m = \lambda_N(1-m)v - rm$, $\dot v = \lambda_N(1-m)v - (r+\alpha_N)v$, namely

$$(m^*, v^*) = \Big(1 - \frac{r+\alpha_N}{\lambda_N},\ \frac{r}{r+\alpha_N}\Big(1 - \frac{r+\alpha_N}{\lambda_N}\Big)\Big).$$

**Theorem.** Let $(m^*, v^*)$ be the endemic equilibrium for the parameters $(\lambda_N, \alpha_N)$ (it exists for large $N$, as $\lambda_N(1-\rho) > r$ eventually), start from i.i.d. states with $\mathbb P(x_i(0) > 0) = m^*$ and $\mathbb E[x_i(0)] = v^*$, take $\alpha_N = \rho\lambda_N$ with $0 < \rho < 1$, $\lambda_N \to \infty$ and $\sqrt{\lambda_N}/\log N \to 0$. Then the rescaled fluctuations

$$\hat\xi^N(t) = \sqrt N\,\frac{m_N(t/\sqrt{\lambda_N}) - m^*}{\lambda_N^{1/4}}, \qquad \hat\eta^N(t) = \lambda_N^{1/4}\sqrt N\bigl(v_N(t/\sqrt{\lambda_N}) - v^*\bigr)$$

converge on every $[0, T]$ to the randomly forced harmonic oscillator

$$d\hat\xi = \rho\,\hat\eta\,dt, \qquad d\hat\eta = -\frac{r}{\rho}(1 - \rho)\hat\xi\,dt + \sqrt{r(1 - \rho)}\,dW, \qquad \hat\xi(0) = \hat\eta(0) = 0,$$

where $W$ is a standard Brownian motion.

(The source's display (37) prints the noise coefficient as $r(1-\rho)$; its proof applies the Ethier–Kurtz diffusion approximation with limiting quadratic-variation matrix $a = \operatorname{diag}(0, r(1-\rho))$, i.e. $\langle\hat\eta\rangle_t = r(1-\rho)\,t$, which is the coefficient $\sqrt{r(1-\rho)}$ (proof of Theorem 5.1, Section 6).)

## Remarks

The source's claims beyond the statement above. The finite system oscillates around the endemic state with frequency $\sqrt{r(1-\rho)}$ (in the time unit $1/\sqrt{\lambda_N}$), a nearly deterministic period and a randomly varying amplitude, although the endemic equilibrium is stable for the deterministic limit; the source finds this reminiscent of the emergence of pandemic waves (abstract; Section 3.1; after Theorem 5.1).

## Sources

- Paolo Dai Pra and Elisa Marini, "Noise-induced oscillations for the mean-field dissipative contact process", Electronic Journal of Probability 30 (2025), 1–31, <https://doi.org/10.1214/25-ejp1358>; numbering as in arXiv:2403.03783: abstract, Section 3.1, Theorem 5.1 and the paragraph after it, Section 6 (proof of Theorem 5.1).
