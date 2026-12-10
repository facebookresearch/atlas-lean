# Feller's branching diffusion as the scaling limit of critical binary branching

Fix $\gamma>0$ and $x\ge0$. For each integer $N\ge1$, start a continuous-time linear birth–death process $Z^N$ from $\lfloor Nx\rfloor$ individuals, with per-individual birth and death rates both equal to $\gamma N/2$. Put $M^N_t=Z^N_t/N$. For every $T>0$, $M^N$ converges in law in $D([0,T],[0,\infty))$ with the Skorokhod $J_1$ topology to Feller's branching diffusion started at $x$.

Its law is the unique law of a continuous $[0,\infty)$-valued process $X$ with $X_0=x$ for which, for every $f\in C_c^2(\mathbb R)$,

$$f(X_t)-f(X_0)-\int_0^t\frac{\gamma}{2}X_s f''(X_s)\,ds$$

is a martingale in the natural filtration. Equivalently, this is the law of the solution of $dX_t=\sqrt{\gamma X_t^+}\,dB_t$, with $u^+=\max(u,0)$; zero is absorbing.

## Depends on

- [Skorokhod space with the $J_1$ topology](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Martingale problems](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)

## Proof depends on

- [Compact containment and C-tightness for rescaled critical binary branching](compact-containment-and-c-tightness-for-critical.md)
- [Taylor expansions on the critical branching grid](uniform-convergence-of-critical-branching-generators.md)
- [Martingale-problem limits on a locally compact state space](../../markov-chains/martingale-problems/martingale-problem-limits-on-a-locally-compact-s.md)
- [Weak SDE representation of one-dimensional martingale-problem solutions](../../stochastic-calculus/stochastic-differential-equations/weak-sde-representation-of-one-dimensional-marti.md)
- [Yamada–Watanabe pathwise uniqueness](../../stochastic-calculus/stochastic-differential-equations/yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md)
- [Yamada–Watanabe theorem](../../stochastic-calculus/stochastic-differential-equations/yamada-watanabe-theorem-weak-existence-pathwise.md)
- [Absorption at zero for Feller's branching diffusion](absorption-at-zero-for-feller-branching-diffusion.md)

## Sources

- D. A. Dawson, [*Introductory Lectures on Stochastic Population Systems*](https://arxiv.org/pdf/1705.03781), §4.4.1, Theorem 4.8(a) (continuous-time birth–death chains). With $m=0$, multiplying the grid generator in (4.50) by $\gamma/2$ gives the jump rates used here. The diffusion generator is given directly by §4.3, equation (4.24), with $m=0$ and variance parameter $\gamma$.
- V. Bansaye and S. Méléard, [*Some stochastic models for structured populations: scaling limits and long time behavior*](https://arxiv.org/pdf/1506.04165), equation (3.2) for the grid generator, and §3.2, proof of Theorem 3.2, pp. 18–19, for martingale identification and Brownian representation.
- E. Baake and A. Wakolbinger, [*Feller's contributions to mathematical biology*](https://arxiv.org/pdf/1501.05278), §2, pp. 2–3, on the accelerated birth–death process, and §3.1.1, equation (5.1′). The discrete-generation Galton–Watson approximation in §3.1.4 is a different result.
