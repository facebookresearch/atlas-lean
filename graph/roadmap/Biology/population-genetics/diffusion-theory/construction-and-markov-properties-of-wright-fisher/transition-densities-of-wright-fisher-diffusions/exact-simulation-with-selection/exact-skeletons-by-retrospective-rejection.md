# Exact skeletons of the Wright–Fisher diffusion with selection by retrospective rejection

Let $\gamma$ be a drift in the class $\mathcal{WF}$ of [drifts for exact rejection sampling of the Wright–Fisher diffusion](exact-simulation-drift-class.md), for the horizon $T > 0$ and starting frequency $x_0 \in [0, 1]$, with $\theta_1, \theta_2 > 0$, the neutral drift $\alpha$, the functions $\tilde\phi$, $\tilde A$ and the constants $\tilde\phi^-$, $\tilde\phi^+$, $\tilde A^+$ as there, and let $M = \tilde\phi^+ - \tilde\phi^-$. A trial consists of three independent random elements: a path $X$ with law $\mathrm{WF}_{\alpha,x_0}$; a [Poisson point process](../../../../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md) $\Phi$ whose intensity is Lebesgue measure on the rectangle $[0, T] \times [0, M]$, with almost surely finitely many points $(t_1, \psi_1), \dots, (t_J, \psi_J)$; and a random variable $U$ uniform on $[0, 1]$. The trial accepts when

$$\tilde\phi(X_{t_j}) - \tilde\phi^- \le \psi_j \quad (j = 1, \dots, J) \qquad\text{and}\qquad U \le \exp\bigl\{\tilde A(X_T) - \tilde A^+\bigr\}.$$

1. A trial accepts with positive probability, and conditionally on acceptance the path $X$ has law $\mathrm{WF}_{\gamma,x_0}$.
2. Acceptance depends on $X$ only through $X_{t_1}, \dots, X_{t_J}$ and $X_T$. Independent trials repeated until the first acceptance, each sampling only these values from the finite-dimensional laws of the neutral diffusion $\mathrm{WF}_{\alpha,x_0}$, return in the pairs $(t_j, X_{t_j})$ and $(T, X_T)$ of the accepting trial the values at those times of a path with law $\mathrm{WF}_{\gamma,x_0}$.

## Remarks

The source's claims beyond the statement above. The source states, without proof, that further points of the accepted path can be filled in by [neutral Wright–Fisher bridges](../diffusion-bridges.md) with drift $\alpha$ (§5.2, p. 21; compare §5.1, p. 19).

## Depends on

- [Drifts for exact rejection sampling of the Wright–Fisher diffusion](exact-simulation-drift-class.md)
- [Poisson point process with finite intensity](../../../../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)
- [Exact sampling of neutral Wright–Fisher marginals with mutation](../exact-simulation-of-the-wright-fisher-diffusion.md), for sampling the neutral diffusion at finitely many times

## Proof depends on

- [Rejection weight of a drift in the exact-simulation class](rejection-weight-for-a-drift-in-the-class.md)
- [Point counts of a Poisson point process are Poisson](../../../../../../Probability/point-processes/poisson-point-processes/map-apply-eq-poisson-measure.md), for the probability that no point lies below the graph

## Sources

- P. A. Jenkins and D. Spanò, Exact simulation of the Wright–Fisher diffusion, Ann. Appl. Probab. 27 (2017), 1478–1509, <https://doi.org/10.1214/16-AAP1236> (not read; unverified); read in arXiv:1506.06998v4, <https://arxiv.org/abs/1506.06998v4>: §5.2, the paragraph after equation (24), Algorithm 7 and the text after it, pp. 20–21, which samples the neutral values with Algorithm 1 and the further values with Algorithm 4; §5.1, the Poisson description before Algorithm 6 and the thinning to a bounded rectangle after it, p. 19.
