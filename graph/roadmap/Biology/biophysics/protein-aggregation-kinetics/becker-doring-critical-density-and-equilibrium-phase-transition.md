# Critical density and supercritical phase transition in the Becker–Döring model

When the partition-coefficient series $A(z) = \sum_{\ell=1}^\infty \ell Q_\ell z^\ell$ has finite radius of convergence $z_s$ and finite critical mass $\rho_s = A(z_s)$, subcritical densities $\rho \le \rho_s$ relax strongly to $Q_\ell z^\ell$, while supercritical densities $\rho > \rho_s$ converge weakly to $Q_\ell z_s^\ell$.

**Theorem (Ball–Carr–Penrose phase transition).** Let $a_\ell > 0$ ($\ell \ge 1$) and $b_\ell > 0$ ($\ell \ge 2$) satisfy $a_\ell, b_\ell = O(\ell / \ln \ell)$ as $\ell \to \infty$, $\lim_{\ell\to\infty} Q_\ell^{1/\ell} = z_s^{-1} \in (0, \infty)$, and finite critical mass

$$
\rho_s = \sum_{\ell=1}^\infty \ell Q_\ell z_s^\ell \in (0, \infty).
$$

Assume further the Ball–Carr–Penrose tail-control hypotheses: (i) there exists a constant $M > 0$ such that $0 \le b_{\ell+1}/z_s - a_\ell \le M$ and $b_\ell / z_s - a_\ell \ge 0$ for all sufficiently large $\ell$; (ii) the initial datum $c(0) \in X^+$ with mass $\rho = \sum_{\ell=1}^\infty \ell c_\ell(0) > 0$ satisfies $\sum_{\ell=1}^\infty c_\ell(0)/(Q_\ell z_s^\ell) < \infty$; and (iii) $c(t)$ is the unique solution with initial datum $c(0)$ (for example when $\sum_{\ell=1}^\infty \ell^2 c_\ell(0) < \infty$).

**1. (Subcritical and critical regime, $0 < \rho \le \rho_s$.)** There is a unique $z \in (0, z_s]$ solving $\sum_{\ell=1}^\infty \ell Q_\ell z^\ell = \rho$, and $c(t)$ converges strongly in the mass norm: $\lim_{t\to\infty} \sum_{\ell=1}^\infty \ell |c_\ell(t) - Q_\ell z^\ell| = 0$.

**2. (Supercritical regime, $\rho > \rho_s$.)** No finite-mass equilibrium of mass $\rho$ exists (Proposition 4.1). As $t \to \infty$, $c_\ell(t) \to Q_\ell z_s^\ell$ for every fixed $\ell \ge 1$ (weak-$*$ convergence in $X^+$).

## Depends on

- [Global existence and mass conservation for the Becker–Döring equations](becker-doring-mass-conservation-and-global-existence.md)
- [Lyapunov free-energy dissipation for the Becker–Döring equations](becker-doring-lyapunov-free-energy-functional.md)

## Proof depends on

- [Global existence and mass conservation for the Becker–Döring equations](becker-doring-mass-conservation-and-global-existence.md)
- [Lyapunov free-energy dissipation for the Becker–Döring equations](becker-doring-lyapunov-free-energy-functional.md)

## Sources

- J. M. Ball, J. Carr, and O. Penrose, "The Becker–Döring cluster equations: basic properties and asymptotic behaviour of solutions", *Communications in Mathematical Physics* 104 (1986), 657–692, Proposition 4.1, Section 5, Theorem 5.5, Theorem 5.6, and Eq. (5.7), [doi:10.1007/BF01211070](https://doi.org/10.1007/BF01211070).
