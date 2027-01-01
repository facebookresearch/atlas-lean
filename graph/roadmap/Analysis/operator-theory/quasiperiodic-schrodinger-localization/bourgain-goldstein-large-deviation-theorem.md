# Bourgain–Goldstein large deviation theorem for analytic cocycles

For a real-analytic quasiperiodic Schrödinger cocycle with positive Lyapunov exponent and Diophantine frequency, the finite-scale log-norm concentrates around $L_N(\omega, E)$ outside a phase set of stretched-exponentially small measure.

Let $v : \mathbb{T} \to \mathbb{R}$ be a real-analytic potential extending holomorphically to $|\mathrm{Im}\,z| < \rho$ ($\rho > 0$), let $\omega \in \mathrm{DC}(\gamma, \tau)$ be a Diophantine frequency ($\gamma > 0$, $\tau > 1$), and let $E \in \mathbb{R}$ lie in a compact energy interval where the Lyapunov exponent satisfies $L(\omega, E) \ge c_0 > 0$.

Then there exist positive constants $\sigma = \sigma(\tau) \in (0, 1)$, $c = c(v, \lambda, \gamma, \tau, c_0) > 0$, and $N_0$ such that for all integers $N \ge N_0$,

$$\mathrm{mes} \left\{ \theta \in \mathbb{T} : \left| \frac{1}{N} \log \|M_N(\theta, \omega, E)\| - L_N(\omega, E) \right| > N^{-\sigma} \right\} \le e^{-c N^\sigma}.$$

In addition, the finite-scale exponents converge quantitatively: $|L_N(\omega, E) - L(\omega, E)| \le C N^{-\sigma}$ for all $N \ge N_0$. The proof exploits the fact that $u_N(\theta) = N^{-1} \log \|M_N(\theta, \omega, E)\|$ is subharmonic on $|\mathrm{Im}\,\theta| < \rho$ with bounded $L^\infty$ norm on each closed smaller strip $|\mathrm{Im}\,\theta|\le\rho'<\rho$, hence has bounded BMO norm and satisfies John–Nirenberg exponential tail bounds on Birkhoff averages along the Diophantine rotation $\theta \mapsto \theta + \omega$.

## Depends on

- [Quasiperiodic Schrödinger operator and $\mathrm{SL}_2(\mathbb{R})$ transfer cocycle](quasiperiodic-schrodinger-operator-and-transfer-cocycle.md)
- [Lyapunov exponent of a quasiperiodic Schrödinger cocycle](lyapunov-exponent-schrodinger-cocycle.md)
- [Diophantine frequency condition on the circle](diophantine-frequency-condition.md)

## Proof depends on

- [Quasiperiodic Schrödinger operator and $\mathrm{SL}_2(\mathbb{R})$ transfer cocycle](quasiperiodic-schrodinger-operator-and-transfer-cocycle.md)
- [Lyapunov exponent of a quasiperiodic Schrödinger cocycle](lyapunov-exponent-schrodinger-cocycle.md)
- [Diophantine frequency condition on the circle](diophantine-frequency-condition.md)
- [Goldstein–Schlag avalanche principle for $\mathrm{SL}_2(\mathbb{R})$ matrix products](avalanche-principle-sl2-matrices.md)
- [John–Nirenberg inequality](../../harmonic-analysis/real-variable-methods/bounded-mean-oscillation/exists-volume-abs-sub-average-gt-le.md)

## Expansion

Decompose the Bourgain–Goldstein large deviation theorem into: (1) Riesz representation of subharmonic functions bounded on a closed smaller strip $|\mathrm{Im}\,z|\le\rho'<\rho$ yielding BMO regularity on $\mathbb{T}$, (2) John–Nirenberg exponential decay of deviations for shifted averages $K^{-1} \sum_{j=0}^{K-1} u(\theta + j\omega)$ using Fourier decay and the Diophantine condition $\mathrm{DC}(\gamma, \tau)$, and (3) induction on scale via the Goldstein–Schlag avalanche principle to upgrade the large deviation bound from scale $N_0$ to all $N \ge N_0$ and prove quantitative convergence $L_N(\omega, E) \to L(\omega, E)$.

## Sources

- J. Bourgain and M. Goldstein, *On nonperturbative localization with quasi-periodic potential*, Ann. of Math. 152(3) (2000), 835–879, §2, [DOI: 10.2307/2661356](https://doi.org/10.2307/2661356).
- J. Bourgain, *Green's Function Estimates for Lattice Schrödinger Operators and Applications*, Princeton University Press (2005), [DOI: 10.1515/9781400837144](https://doi.org/10.1515/9781400837144).
