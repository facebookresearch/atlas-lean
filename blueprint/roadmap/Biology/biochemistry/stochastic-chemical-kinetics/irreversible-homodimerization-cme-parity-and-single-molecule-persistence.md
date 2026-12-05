# Parity conservation and single-molecule persistence in homodimerization

In the discrete CME for irreversible homodimerization $2A \to B$ with positive rate constant and any volume $V > 0$, the propensity $a(n) = c_V n(n-1)/2$ vanishes identically at $n = 1$, so a system starting from $n_0 = 1$ molecule satisfies $\mathbb{P}(N_A(t) = 1) = 1$ for all $t \ge 0$, in contrast to deterministic depletion.

**Setting.** Consider the discrete CME of irreversible homodimerization $2A \to B$ on $\mathbb{N}$ with strictly positive pair-rate parameter $c_V > 0$ (covering both $c_V = k / V$ with $a(n) = k n(n-1)/(2V)$ and $c_V = 2 k / V$ with $\lambda^V(n) = k n(n-1)/V$), propensity $a(n) = \frac{1}{2} c_V n(n - 1)$, stoichiometric jump $n \mapsto n - 2$, and deterministic initial copy number $N_A(0) = n_0 \in \mathbb{N}$. Because $N_A(t) \in \{0, 1, \dots, n_0\}$, the CME is a finite linear ODE system on a finite state space and admits a unique global solution.

**Theorem (Parity conservation and single-molecule persistence).**

1. **Exact parity conservation:** For every $n_0 \in \mathbb{N}$ and every $t \ge 0$, the CME probability mass is supported exclusively on $\{n \in \{0, \dots, n_0\} : n \equiv n_0 \pmod{2}\}$; hence $\mathbb{P}(N_A(t) \equiv n_0 \pmod{2}) = 1$.
2. **Single-molecule persistence ($n_0 = 1$):** At $n = 1$, $a(1) = \frac{1}{2} c_V \cdot 1 \cdot (1 - 1) = 0$ and no state $n \ge 3$ is populated when $n_0 = 1$, so the CME reduces to $\frac{d}{dt} P(1, t) = 0$ with $P(1, 0) = 1$, proving

$$\mathbb{P}(N_A(t) = 1) = 1 \qquad \text{and} \qquad \mathbb{E}[N_A(t)] = 1 \qquad (\forall t \ge 0).$$

In particular, at $V = 1$ and $n_0 = 1$, the exact stochastic mean concentration $\mathbb{E}[N_A(t)/V] \equiv 1$ never decays, in contrast to the deterministic ODE $c_A(t) = (1 + 2 k t)^{-1}$, which predicts depletion to $0$.

3. **Absorbing long-time limit for arbitrary $n_0$:** Because $a(n) > 0$ for all $n \ge 2$ and $a(0) = a(1) = 0$, the absorbing limit is $\lim_{t \to \infty} \mathbb{P}(N_A(t) = n_0 \bmod 2) = 1$; thus every odd initial count $n_0$ retains exactly one unreacted molecule almost surely as $t \to \infty$.

## Depends on

- [Chemical master equation for stochastic reaction networks](chemical-master-equation.md)
- [Irreversible homodimerization reaction network](irreversible-homodimerization-network.md)
- [Deterministic depletion in irreversible homodimerization](irreversible-homodimerization-deterministic-depletion.md)

## Proof depends on

- [Chemical master equation for stochastic reaction networks](chemical-master-equation.md)
- [Irreversible homodimerization reaction network](irreversible-homodimerization-network.md)
- [Deterministic depletion in irreversible homodimerization](irreversible-homodimerization-deterministic-depletion.md)
- [First-moment equation of the CME and bimolecular closure discrepancy](cme-first-moment-equation-and-closure-discrepancy.md)

## Sources

- D. J. Higham, "Modeling and Simulating Chemical Reactions", *SIAM Review* 50(2) (2008), 347–368, Sec. 3 (dimerization propensity) and Sec. 7, Eqs. (15)–(16). <https://doi.org/10.1137/060666457>
- D. F. Anderson and T. G. Kurtz, *Stochastic Analysis of Biochemical Systems*, Springer (2015), Ch. 1, §§1.1–1.2. <https://doi.org/10.1007/978-3-319-16895-1>
- D. T. Gillespie, "Stochastic Simulation of Chemical Kinetics", *Annual Review of Physical Chemistry* 58 (2007), 35–55, Sec. 2. <https://doi.org/10.1146/annurev.physchem.58.032806.104637>
