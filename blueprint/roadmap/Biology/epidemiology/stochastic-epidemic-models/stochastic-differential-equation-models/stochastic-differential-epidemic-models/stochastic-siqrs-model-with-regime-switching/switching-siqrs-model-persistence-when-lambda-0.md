# Switching SIQRS model: persistence when lambda > 0

This page concerns the stochastic SIQRS epidemic model with Markov regime switching when the invasion rate $\lambda$ of the disease is positive. It asks whether the process has a stationary distribution on the interior of the state space, and how fast its transition probabilities approach it.

**Model.** Susceptible $S$, infected $I$, quarantined $Q$ and recovered $R$ hosts, with recovered hosts losing immunity, live in an environment $r(t)$ given by an irreducible continuous-time Markov chain on $\mathcal M = \{1,\dots,m_0\}$, independent of standard Brownian motions $W_1,\dots,W_4$:

$$\begin{aligned}
dS &= \big[A(r) - F(S,I,r)I - \mu(r)S + \gamma_5(r)R\big]dt + \sigma_1(r)S\,dW_1,\\
dI &= \big[F(S,I,r) - \mu(r) - \gamma_1(r) - \gamma_2(r)\big]I\,dt + \sigma_2(r)I\,dW_2,\\
dQ &= \big[\gamma_2(r)I - (\mu(r) + \gamma_3(r) + \gamma_4(r))Q\big]dt + \sigma_3(r)Q\,dW_3,\\
dR &= \big[\gamma_3(r)Q - (\mu(r) + \gamma_5(r))R\big]dt + \sigma_4(r)R\,dW_4,
\end{aligned}$$

with noise intensities $\sigma_i \ne 0$, $i = 1,\dots,4$. All coefficients are functions of the environment state $k \in \mathcal M$, evaluated at $k = r(t)$. Here $A$ is recruitment, $\mu$ natural death, $\gamma_1$ disease death, $\gamma_2$ quarantine, $\gamma_3$ recovery, $\gamma_4$ death in quarantine, $\gamma_5$ loss of immunity, and $F(S,I,k)$ a per-infective incidence function satisfying: $F(\cdot,\cdot,k)$ is locally Lipschitz on $\mathbb R_+^2$ for each $k$; $F$ is continuous in $i$ at $i = 0$ uniformly in $s$, $\lim_{i\to0}\sup_{s\ge0,\,k\in\mathcal M}|F(s,i,k) - F(s,0,k)| = 0$; $F(s,0,k)$ is non-decreasing in $s$; and $F(s,0,k) \le C_F(s+1)$ for some $C_F > 0$ (bilinear, Holling type II and Beddington–DeAngelis forms satisfy these). Let $c_2(k) = \mu(k) + \gamma_1(k) + \gamma_2(k)$. An initial condition $j = (s,i,q,r,k)$ of $(S,I,Q,R,r)$ is interior when $(s,i,q,r) \in (0,\infty)^4$. Write $P(t,j,\cdot)$ for the transition probability of the Markov process $(S,I,Q,R,r)$, that is, the law of $(S(t),I(t),Q(t),R(t),r(t))$ started at $j$, and $\|\cdot\|$ for the total variation norm.

**Threshold.** Without infection, the susceptible class solves $dS = [A(r) - \mu(r)S]dt + \sigma_1(r)S\,dW_1$ (the first equation with $I = Q = R = 0$), and the pair $(S, r)$ has a unique invariant probability measure $\nu_0$ on $(0,\infty)\times\mathcal M$. Define the invasion rate of the disease

$$\lambda = \sum_{k\in\mathcal M}\int_{(0,\infty)}\Big[F(s,0,k) - c_2(k) - \frac{\sigma_2^2(k)}{2}\Big]\nu_0(ds,\{k\}).$$

**Theorem.** If $\lambda > 0$, then $(S,I,Q,R,r)$ has a unique invariant probability measure $\mu^*$ on $(0,\infty)^4\times\mathcal M$, and transition probabilities converge to it exponentially fast in total variation: there is $\rho > 0$ such that for every interior initial condition $j \in (0,\infty)^4\times\mathcal M$, $\lim_{t\to\infty}e^{\rho t}\|P(t,j,\cdot) - \mu^*\| = 0$.

## Proof sketch

$\lambda$ is the Lyapunov exponent of $I$ when it is rare: by Itô's formula $d\ln I = [F(S,I,r) - c_2(r) - \sigma_2^2(r)/2]dt + \sigma_2\,dW_2$, and when $I$ is small, $(S,r)$ is close to the disease-free process, whose ergodic averages are governed by $\nu_0$. For $\lambda > 0$, the boundary is repelling on average, which yields a Foster–Lyapunov drift condition for a function penalizing both large populations and small $I$; together with the non-degeneracy $\sigma_i \ne 0$ and irreducibility of the switching, this gives a unique invariant measure and exponential ergodicity (in the framework of stochastic persistence for Kolmogorov systems of Hening and Nguyen).

## Sources

- Alexandru Hening, Dang H. Nguyen, Trang Ta and Sergiu C. Ungureanu, "Long-term behavior of stochastic SIQRS epidemic models", *Journal of Mathematical Biology* 90 (2025), 41, <https://doi.org/10.1007/s00285-025-02204-1>. Preprint version: arXiv:2406.01718 (2024), section on the case $\lambda > 0$, Theorem t:pers, <https://doi.org/10.48550/arXiv.2406.01718>.
