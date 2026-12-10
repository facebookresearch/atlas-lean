# Poisson limit of sweep times with dormancy

In a seasonal population with a seed bank, beneficial mutations for summer and for winter repeatedly sweep through the active population. This page asks when these selective sweeps happen, measured on the time scale between sweeps, in both parameter regimes of the model.

**Model.** A discrete-time population has $N$ active and $K_N$ dormant (seed-bank) individuals. The environment $R_N(m) \in \{1, -1\}$ is $1$ (summer) for $V_N$ generations and $-1$ (winter) for $U_N - V_N$ generations, periodically. Each individual has a type $k \in \mathbb{Z}$ with fitness $(1 + s_N)^{k R_N(m)}$ in generation $m$; initially all types are $0$. Each generation, $c_N$ dormant individuals become active and $c_N$ active ones become dormant, both chosen at random; the other $N - c_N$ active individuals choose parents from the previous active generation with probability proportional to fitness and inherit the parent's type, except that with probability $\mu_N$ each the type moves up or down by one. Assume $s_N \to s \in (0, \infty]$, $V_N / U_N \to \beta \in (0,1)$, $U_N \gg \log N$, $c_N \ll N$ and $N^b \mu_N \to \infty$ for some $b > 0$, where $x_N \ll y_N$ (or $y_N \gg x_N$) means $x_N / y_N \to 0$ as $N \to \infty$. Let $\omega(u)$ be the survival probability of a Galton–Watson process with Poisson$(1+u)$ offspring, with $\omega(\infty) = 1$, and $\rho_N = N\mu_N\,\omega(s_N)$, the per-generation probability of a mutation that will sweep.

**Sweep times.** Let $A_{k,N}(m)$ count the active individuals of type $k$ in generation $m$, and write $X_{k,N}(m) = A_{k,N}(m)/N$ for the fraction of type $k$ among the $N$ active individuals. For $a \in (0,1)$ let $S_{k,N}(a) = \min\{m \ge 0 : X_{k,N}(m) > a\}$ be the first generation in which type $k$ exceeds fraction $a$ of the active population.

**Regimes.** Regime 1: $c_N/(K_N\rho_N) \to \alpha \in (0,\infty)$ and $U_N \rho_N \to \theta \in (0, \infty)$, with limiting environment $R(t) = 1$ on $[j\theta, j\theta + \beta\theta)$ for integers $j \ge 0$ and $R(t) = -1$ otherwise. Regime 2: $U_N \ll K_N / c_N \ll \rho_N^{-1}$ and $c_N^2 U_N^2 / (K_N \log N) \to \infty$. Let $\mathcal{N}^\pm$ be independent Poisson processes on $[0, \infty)$ with intensities $\mathbf{1}\{R(t) = \pm 1\}$ (Regime 1), respectively $\beta$ and $1 - \beta$ (Regime 2). For $k \ge 1$ let $T_k$ be the $k$-th jump time of $\mathcal{N}^+$ and $T_{-k}$ the $k$-th jump time of $\mathcal{N}^-$, and let $T_0 = 0$. Write $\Rightarrow$ for convergence in distribution as $N \to \infty$.

**Theorem.** In both regimes, fix an integer $K \ge 1$; for $a \in (0,1)$, the first times $S_{k,N}(a)$ at which type $k$ exceeds fraction $a$ of the active population satisfy $(\rho_N S_{k,N}(a))_{|k| \le K} \Rightarrow (T_k)_{|k| \le K}$.

## Expansion

Strong selection makes each beneficial mutation sweep in $O(\log N)$ generations, much shorter than a season, so sweeps arrive as a Poisson process run only in the season in which they are beneficial. With a seed bank, the type that won the last summer is stored and re-emerges at the start of the next summer, so the positive and negative lineages each accumulate their own sweeps.

## Sources

- Fernando Cordero, Adrián González Casanova and Jason Schweinsberg, "Two waves of adaptation: Speciation induced by dormancy in a model with changing environment", Stoch. Process. Appl. 202 (2026), 105076, <https://doi.org/10.1016/j.spa.2026.105076>. Numbering follows the arXiv version, arXiv:2410.10890 (2024): Theorem 1, <https://doi.org/10.48550/arXiv.2410.10890>.
