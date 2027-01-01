# Off-diagonal exponential decay of finite-volume Green's functions

Outside a resonant phase set of subexponentially small measure, $E$ avoids the finite-volume Dirichlet spectrum and the Green's function entries $G_{[0, N-1]}(E; x, y)$ decay exponentially in $|x - y|$ at rate governed by the Lyapunov exponent.

For a finite integer interval $\Lambda = [a, b] \cap \mathbb{Z}$ of length $N = b - a + 1$, let $H_{\theta, \omega, \Lambda}$ be the Dirichlet restriction of $H_{\theta, \omega}$ to $\ell^2(\Lambda)$, and whenever $E \notin \mathrm{spec}(H_{\theta, \omega, \Lambda})$ let $G_\Lambda(E) = (H_{\theta, \omega, \Lambda} - E)^{-1}$ denote its finite-volume Green's function.

Under the hypotheses of the Bourgain–Goldstein large deviation theorem (real-analytic potential $v$, Diophantine frequency $\omega \in \mathrm{DC}(\gamma, \tau)$, and $L(\omega, E) \ge c_0 > 0$), there exist $\sigma, c, \delta > 0$ and $N_0$ such that for every $N \ge N_0$ there is a bad set $\Omega_N(E) \subseteq \mathbb{T}$ with $\mathrm{mes}(\Omega_N(E)) \le e^{-c N^\sigma}$ such that for every $\theta \in \mathbb{T} \setminus \Omega_N(E)$:

1. $E \notin \mathrm{spec}(H_{\theta, \omega, [0, N-1]})$, and the resolvent satisfies $\|G_{[0, N-1]}(E)\| \le e^{N^{1 - \delta}}$;
2. for all $x, y \in [0, N - 1]$ with $|x - y| \ge N/10$,

$$|G_{[0, N-1]}(E; x, y)| \le e^{-L(\omega, E) |x - y| + N^{1 - \delta}}.$$

The proof expresses each matrix entry $G_{[0, N-1]}(E; x, y)$ by Cramer's rule as a ratio of Dirichlet determinants, identifies those determinants, up to sign, with entries of the transfer matrices of the corresponding subintervals, with their own lengths and shifted phases, and uses the transfer-norm bound for the numerator. The denominator requires a separate lower-tail estimate for the Dirichlet determinant; the norm alone does not control an individual entry from below.

## Depends on

- [Quasiperiodic Schrödinger operator and $\mathrm{SL}_2(\mathbb{R})$ transfer cocycle](quasiperiodic-schrodinger-operator-and-transfer-cocycle.md)
- [Lyapunov exponent of a quasiperiodic Schrödinger cocycle](lyapunov-exponent-schrodinger-cocycle.md)
- [Diophantine frequency condition on the circle](diophantine-frequency-condition.md)

## Proof depends on

- [Quasiperiodic Schrödinger operator and $\mathrm{SL}_2(\mathbb{R})$ transfer cocycle](quasiperiodic-schrodinger-operator-and-transfer-cocycle.md)
- [Lyapunov exponent of a quasiperiodic Schrödinger cocycle](lyapunov-exponent-schrodinger-cocycle.md)
- [Diophantine frequency condition on the circle](diophantine-frequency-condition.md)
- [Bourgain–Goldstein large deviation theorem for analytic cocycles](bourgain-goldstein-large-deviation-theorem.md)
- [Goldstein–Schlag avalanche principle for $\mathrm{SL}_2(\mathbb{R})$ matrix products](avalanche-principle-sl2-matrices.md)

## Sources

- J. Bourgain and M. Goldstein, *On nonperturbative localization with quasi-periodic potential*, Ann. of Math. 152(3) (2000), 835–879, §3–4, [DOI: 10.2307/2661356](https://doi.org/10.2307/2661356).
- J. Bourgain, *Green's Function Estimates for Lattice Schrödinger Operators and Applications*, Princeton University Press (2005), [DOI: 10.1515/9781400837144](https://doi.org/10.1515/9781400837144).
