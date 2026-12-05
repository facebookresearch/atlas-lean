# Kurtz large-volume scaling limit of irreversible homodimerization

Removing the fixed small-volume condition $V = 1, n_0 = 1$ and taking the Kurtz thermodynamic scaling limit $V \to \infty$ with initial concentration $n_0(V)/V \to c_0 > 0$ recovers the deterministic homodimerization ODE uniformly in probability on every finite horizon $[0, T]$, reconciling the discrete parity remnant as an $O(1/V)$ finite-size effect.

**Setting.** For each integer volume $V \in \mathbb{N}_{\ge 1}$, let $N_A^V(t) \in \mathbb{N}$ be the random time-change jump process of irreversible homodimerization $2A \to B$ with stoichiometry $\zeta_A = -2$, rate constant $k > 0$, volume-scaled falling-factorial propensity

$$\lambda^V(n) = V k \frac{n(n - 1)}{V^2} = \frac{k}{V}\, n(n - 1) = \frac{2 k}{V} \binom{n}{2},$$

and initial count $N_A^V(0) = n_0(V) \in \mathbb{N}$ satisfying $n_0(V) / V \to c_0 > 0$ as $V \to \infty$. Write the rescaled concentration process $C^V(t) = N_A^V(t) / V$ and the deterministic solution $c(t) = c_0 / (1 + 2 k c_0 t)$.

**Theorem (Kurtz large-volume limit for $2A \to B$).** Under the scaling above, the hypotheses of Kurtz's law of large numbers for stochastic mass-action kinetics are all satisfied: finite species and reactions, positive rate constant $k > 0$, locally Lipschitz macroscopic rate $\beta(u) = k u^2$ with scaled propensity error $|V^{-1}\lambda^V(V u) - k u^2| = k u / V \le k C / V$ on $[0, C]$, and $C^V(0) \to c_0$ in probability. Therefore, for every finite horizon $T > 0$ and every $\varepsilon > 0$,

$$\lim_{V \to \infty} \mathbb{P}\left(\sup_{0 \le t \le T} \left|\frac{N_A^V(t)}{V} - \frac{c_0}{1 + 2 k c_0 t}\right| \ge \varepsilon\right) = 0.$$

**Rate-convention note.** If instead the volume-scaled propensity is written with combinatorial parameter $k$ as $a_V(n) = \frac{k}{2 V} n(n - 1)$, then $V^{-1} a_V(V u) \to \frac{1}{2} k u^2$ and the same theorem yields uniform convergence in probability to the solution $c_0 / (1 + k c_0 t)$ of $\dot{c} = -k c^2$ (replacing $2k$ by $k$). In both conventions, the single-molecule parity remnant at odd $n_0(V)$ contributes at most $1/V \to 0$ in concentration units, explaining why the $V = 1, n_0 = 1$ discrepancy disappears in the thermodynamic limit.

## Depends on

- [Irreversible homodimerization reaction network](irreversible-homodimerization-network.md)
- [Deterministic depletion in irreversible homodimerization](irreversible-homodimerization-deterministic-depletion.md)
- [Parity conservation and single-molecule persistence in homodimerization](irreversible-homodimerization-cme-parity-and-single-molecule-persistence.md)
- [Stochastic mass-action propensity at system size N](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/mass-action-propensity.md)
- [Kurtz's law of large numbers for stochastic mass-action kinetics](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/tendsto-measure-deviation-mass-action.md)

## Proof depends on

- [Irreversible homodimerization reaction network](irreversible-homodimerization-network.md)
- [Deterministic depletion in irreversible homodimerization](irreversible-homodimerization-deterministic-depletion.md)
- [Parity conservation and single-molecule persistence in homodimerization](irreversible-homodimerization-cme-parity-and-single-molecule-persistence.md)
- [Stochastic mass-action propensity at system size N](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/mass-action-propensity.md)
- [Kurtz's law of large numbers for stochastic mass-action kinetics](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/tendsto-measure-deviation-mass-action.md)

## Sources

- T. G. Kurtz, "The Relationship between Stochastic and Deterministic Models for Chemical Reactions", *The Journal of Chemical Physics* 57(7) (1972), 2976–2978, Sec. II (classical scaling limit for chemical reactions). <https://doi.org/10.1063/1.1678692>
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), Ch. 11, §2, Theorem 2.1. <https://doi.org/10.1002/9780470316658>
- D. F. Anderson and T. G. Kurtz, *Stochastic Analysis of Biochemical Systems*, Springer (2015), Ch. 2 (classical scaling and law of large numbers). <https://doi.org/10.1007/978-3-319-16895-1>
