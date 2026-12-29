# Limit points of Wright–Fisher chains solve the martingale problem with selection and mutation

Fix $\alpha \in \mathbb{R}$, $\theta_1, \theta_2 \ge 0$ and $T > 0$, and let $X^M$ be the Wright–Fisher chains on $M$ gene copies with $s = \alpha / M$ and $u_i = \theta_i / (2M)$ (for all $M > \max(\lvert\alpha\rvert, \theta_1/2, \theta_2/2)$, so that $0 \le u_i \le 1$ and $s > -1$ and the transition below is well defined), run at time scale $M$, with initial laws converging, $X^M_0 \Rightarrow \mu$. Then every subsequential limit in distribution of $X^M$ in $D([0, T], [0, 1])$ solves the martingale problem for $(\mathcal{L}_{\alpha, \theta}, \mu)$.

## Depends on

- [Allele frequency after one generation of two-way mutation](../wright-fisher-diffusion-with-mutation/mutated-freq.md)
- [Generator of the Wright–Fisher diffusion with selection and mutation](selection-mutation-generator.md)
- [Skorokhod space for a metric state space with the J1 topology](../../../../Probability/convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Martingale problems](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Martingale problem for the Wright–Fisher diffusion with selection and two-way mutation](../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)

## Proof depends on

- [Existence by approximation: limits of chains solve the limit martingale problem](../../../../Probability/markov-chains/martingale-problems/existence-by-approximation-limits-of-chains-solv.md)
- [A countable polynomial core for the Wright–Fisher generator with selection and mutation](countable-polynomial-graph-core-for-l-alpha-thet.md)
- [Uniform generator convergence of the Wright–Fisher chain with selection and mutation](../wright-fisher-diffusion-with-mutation/uniform-generator-convergence-with-selection-and.md)
- [C-tightness of rescaled Wright–Fisher chains with selection and mutation](../wright-fisher-diffusion-with-mutation/c-tightness-of-rescaled-wf-chains-with-selection.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 4, Section 8 (convergence via martingale problems).
