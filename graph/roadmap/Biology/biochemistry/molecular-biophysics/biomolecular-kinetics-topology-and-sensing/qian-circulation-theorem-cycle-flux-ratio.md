# Qian-Qian circulation theorem: one-way cycle fluxes of a stationary Markov chain have ratio equal to the exponential of the cycle affinity

Trajectories of a stationary Markov chain decompose into cycles whose circulation rates exist almost surely, and the ratio of the rates of a cycle and its reversal equals the product of forward over backward transition probabilities along the cycle.

Let $(X_n)$ be an irreducible positive recurrent Markov chain on a countable state space $S$ with transition probabilities $p_{ij}$ such that $p_{ij}>0$ if and only if $p_{ji}>0$. Erase loops from the trajectory as they close: each closed loop is a directed cycle $c=(i_1,\dots,i_s)$ of distinct states. Let $w_c$ be the almost-sure limit of the number of times $c$ is erased up to time $n$, divided by $n$, and let $c^-$ be the reversed cycle.

**Theorem (Qian and Qian, 1982).** Under the hypotheses above, the limits $w_c$ exist and are deterministic, and for every cycle:

$$
\frac{w_c}{w_{c^-}}=\frac{p_{i_1i_2}\,p_{i_2i_3}\cdots p_{i_si_1}}{p_{i_2i_1}\,p_{i_3i_2}\cdots p_{i_1i_s}} .
$$

Consequently the chain is reversible if and only if $w_c=w_{c^-}$ for every cycle, which is Kolmogorov's criterion; in continuous time the same holds with rates, and the logarithm of the ratio is the cycle affinity that drives net circulation in enzyme cycles.

## Depends on

None.

## Proof depends on

- [Kolmogorov's cycle theorem](../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/kolmogorov-cycle-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Loop erasure of trajectories and cycle skipping.
2. Almost-sure existence of circulation rates via the ergodic theorem.
3. Ratio formula for opposite circulations.
4. Characterization of reversibility by vanishing net circulations (Kolmogorov's cycle theorem).

## Sources

- [M.-P. Qian and M. Qian, *Circulation for recurrent Markov chains*, Zeitschrift fur Wahrscheinlichkeitstheorie und verwandte Gebiete 59(2) (1982), 203-210.](https://doi.org/10.1007/BF00531744)
- [D.-Q. Jiang, M. Qian and M.-P. Qian, Mathematical Theory of Nonequilibrium Steady States, Lecture Notes in Mathematics 1833, Springer (2004).](https://doi.org/10.1007/b94615)
