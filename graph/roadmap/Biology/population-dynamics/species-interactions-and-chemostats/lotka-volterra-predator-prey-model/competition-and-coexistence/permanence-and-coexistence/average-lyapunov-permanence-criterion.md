# Average Lyapunov function permanence criterion

A dissipative $n$-species Lotka–Volterra system is permanent whenever there exists a positive weight vector $p \in \mathbb{R}_{>0}^n$ whose weighted invasion rate $\sum_i p_i (r_i + (Ax)_i)$ has positive average against every ergodic invariant probability measure on the extinction boundary; when every boundary $\omega$-limit set consists of boundary equilibria, it suffices that this rate is strictly positive at every boundary equilibrium.

**Setting.** Let $\dot{x}_i = x_i(r_i + (A x)_i)$ be a generalized $n$-species Lotka–Volterra system on $\mathbb{R}_{\ge 0}^n$ that is **dissipative** (all solutions exist globally and eventually enter a fixed compact absorbing ball $\{x \in \mathbb{R}_{\ge 0}^n : \|x\| \le M\}$). For positive exponents $p = (p_1, \dots, p_n) \in \mathbb{R}_{>0}^n$, define the **average Lyapunov function** $P(x) = \prod_{i=1}^n x_i^{p_i}$ on $\mathbb{R}_{\ge 0}^n$, whose logarithmic orbital derivative on $\mathbb{R}_{>0}^n$ is

$$\Psi(x) = \frac{\dot{P}(x)}{P(x)} = \sum_{i=1}^n p_i \bigl(r_i + (A x)_i\bigr).$$

**Theorem (Hofbauer–Hutson average Lyapunov permanence).**

1. **General criterion:** If there exists $p \in \mathbb{R}_{>0}^n$ such that for every $x \in \partial \mathbb{R}_{\ge 0}^n$ (with $\|x\| \le M$) there exists $T > 0$ with $\int_0^T \Psi(\phi_t(x))\, dt > 0$ (equivalently, $\int \Psi\, d\mu > 0$ for every ergodic invariant Borel probability measure $\mu$ supported on the compact boundary attractor), then the system is permanent.
2. **Boundary-equilibrium linear inequality test:** If every $\omega$-limit set on $\partial \mathbb{R}_{\ge 0}^n$ consists only of boundary equilibria and there exists $p \in \mathbb{R}_{>0}^n$ with $\sum_{i=1}^n p_i(r_i + (A \bar{x})_i) > 0$ at every boundary equilibrium $\bar{x} \in \partial \mathbb{R}_{\ge 0}^n$, then the system is permanent.

## Depends on

- [Generalized n-species Lotka–Volterra system and permanence](generalized-n-species-lotka-volterra-system.md)
- [Permanence of replicator equations by average Lyapunov functions](../../../../replicator-dynamics-and-evolutionary-stability/replicator-dynamics/permanence-criterion-via-average-lyapunov-functions-hofbauer-1981-jans.md)

## Proof depends on

- [Generalized n-species Lotka–Volterra system and permanence](generalized-n-species-lotka-volterra-system.md)
- [Permanence of replicator equations by average Lyapunov functions](../../../../replicator-dynamics-and-evolutionary-stability/replicator-dynamics/permanence-criterion-via-average-lyapunov-functions-hofbauer-1981-jans.md)

## Sources

- J. Hofbauer, "A general cooperation theorem for hypercycles", *Monatshefte für Mathematik* 91(3) (1981), 233–240. <https://doi.org/10.1007/bf01301790>
- V. Hutson, "A theorem on average Liapunov functions", *Monatshefte für Mathematik* 98(4) (1984), 267–275, Theorem 2.2. <https://doi.org/10.1007/bf01540776>
- J. Hofbauer and K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge University Press (1998), Ch. 13, Theorem 13.6.1. <https://doi.org/10.1017/cbo9781139173179>
