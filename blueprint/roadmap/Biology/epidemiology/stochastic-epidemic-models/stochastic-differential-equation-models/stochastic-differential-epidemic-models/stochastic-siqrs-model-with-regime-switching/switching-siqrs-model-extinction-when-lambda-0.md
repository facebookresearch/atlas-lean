# Switching SIQRS model: extinction when lambda < 0

This page concerns the stochastic SIQRS epidemic model with Markov regime switching when the invasion rate $\lambda$ of the disease is negative. It asks how the infected, quarantined and recovered classes behave in the long run, and where the occupation measures of the process go.

**Model.** Susceptible $S$, infected $I$, quarantined $Q$ and recovered $R$ hosts, with recovered hosts losing immunity, live in an environment $r(t)$ given by an irreducible continuous-time Markov chain on $\mathcal M = \{1,\dots,m_0\}$, independent of standard Brownian motions $W_1,\dots,W_4$:

$$\begin{aligned}
dS &= \big[A(r) - F(S,I,r)I - \mu(r)S + \gamma_5(r)R\big]dt + \sigma_1(r)S\,dW_1,\\
dI &= \big[F(S,I,r) - \mu(r) - \gamma_1(r) - \gamma_2(r)\big]I\,dt + \sigma_2(r)I\,dW_2,\\
dQ &= \big[\gamma_2(r)I - (\mu(r) + \gamma_3(r) + \gamma_4(r))Q\big]dt + \sigma_3(r)Q\,dW_3,\\
dR &= \big[\gamma_3(r)Q - (\mu(r) + \gamma_5(r))R\big]dt + \sigma_4(r)R\,dW_4,
\end{aligned}$$

with noise intensities $\sigma_i \ne 0$, $i = 1,\dots,4$. All coefficients are functions of the environment state $k \in \mathcal M$, evaluated at $k = r(t)$. Here $A$ is recruitment, $\mu$ natural death, $\gamma_1$ disease death, $\gamma_2$ quarantine, $\gamma_3$ recovery, $\gamma_4$ death in quarantine, $\gamma_5$ loss of immunity, and $F(S,I,k)$ a per-infective incidence function satisfying: $F(\cdot,\cdot,k)$ is locally Lipschitz on $\mathbb R_+^2$ for each $k$; $F$ is continuous in $i$ at $i = 0$ uniformly in $s$, $\lim_{i\to0}\sup_{s\ge0,\,k\in\mathcal M}|F(s,i,k) - F(s,0,k)| = 0$; $F(s,0,k)$ is non-decreasing in $s$; and $F(s,0,k) \le C_F(s+1)$ for some $C_F > 0$ (bilinear, Holling type II and Beddington–DeAngelis forms satisfy these). Let $c_2(k) = \mu(k) + \gamma_1(k) + \gamma_2(k)$. Write $\mathbb R^4_+ = \{(s,i,q,r) : s, i, q, r \ge 0\}$. An initial condition $(s,i,q,r,k)$ of $(S,I,Q,R,r)$ is interior when $s, i, q, r > 0$.

**Threshold.** Without infection, the susceptible class solves $dS = [A(r) - \mu(r)S]dt + \sigma_1(r)S\,dW_1$ (the first equation with $I = Q = R = 0$), and the pair $(S, r)$ has a unique invariant probability measure $\nu_0$ on $(0,\infty)\times\mathcal M$. Through the embedding $(s,k)\mapsto(s,0,0,0,k)$, $\nu_0$ is also a measure on $\mathbb R^4_+\times\mathcal M$ concentrated on $I = Q = R = 0$. Define the invasion rate of the disease

$$\lambda = \sum_{k\in\mathcal M}\int_{(0,\infty)}\Big[F(s,0,k) - c_2(k) - \frac{\sigma_2^2(k)}{2}\Big]\nu_0(ds,\{k\}).$$

The occupation measures of $(S,I,Q,R,r)$ are the random probability measures $\tilde\Pi^t(B) = \frac1t\int_0^t \mathbf 1\{(S(u),I(u),Q(u),R(u),r(u))\in B\}\,du$, for $t > 0$ and Borel sets $B \subseteq \mathbb R^4_+\times\mathcal M$.

**Theorem.** If $\lambda < 0$, then from every interior initial condition, almost surely $\lim_{t\to\infty}\frac{\ln I(t)}{t} = \lambda$, $\lim_{t\to\infty}\frac{\ln Q(t)}{t} < 0$, $\lim_{t\to\infty}\frac{\ln R(t)}{t} < 0$, and the occupation measures of $(S,I,Q,R,r)$ converge weakly to $\nu_0$ (concentrated on $I = Q = R = 0$).

## Proof sketch

$\lambda$ is the Lyapunov exponent of $I$ when it is rare: by Itô's formula $d\ln I = [F(S,I,r) - c_2(r) - \sigma_2^2(r)/2]dt + \sigma_2\,dW_2$, and when $I$ is small, $(S,r)$ is close to the disease-free process, whose ergodic averages are governed by $\nu_0$. For $\lambda < 0$, ergodicity of the boundary process and the strong law for the martingale term give $\frac1t\ln I \to \lambda$; $Q$ and $R$ are then driven by an exponentially vanishing input.

## Sources

- Alexandru Hening, Dang H. Nguyen, Trang Ta and Sergiu C. Ungureanu, "Long-term behavior of stochastic SIQRS epidemic models", *Journal of Mathematical Biology* 90 (2025), 41, <https://doi.org/10.1007/s00285-025-02204-1>. Preprint version: arXiv:2406.01718 (2024), subsection "Extinction", Theorem t:ext, <https://doi.org/10.48550/arXiv.2406.01718>.
