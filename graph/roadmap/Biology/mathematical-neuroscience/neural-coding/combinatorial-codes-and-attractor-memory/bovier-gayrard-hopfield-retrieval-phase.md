# Bovier-Gayrard rigorous retrieval phase of the Hopfield model

For the Hopfield model at low temperature and small load, the Gibbs distribution of the pattern overlaps concentrates on small balls around the Mattis retrieval states, rigorously establishing the retrieval phase.

Let the Hopfield Hamiltonian be $H_N(\sigma) = -\frac{N}{2} \sum_{\mu=1}^{p} m_\mu(\sigma)^2$ with overlaps $m_\mu(\sigma) = N^{-1} \sum_i \xi_i^\mu \sigma_i$ for independent uniform patterns $\xi^\mu \in \{-1,1\}^N$, with $p = p(N) \ge 1$ an integer satisfying $p(N)/N \to \alpha > 0$; let $\mu_{\beta,N} \propto e^{-\beta H_N}$ be the Gibbs measure at inverse temperature $\beta > 1$, and let $a(\beta) > 0$ be the positive solution of $a = \tanh(\beta a)$.

**Theorem (Bovier and Gayrard, 1997).** Under the hypotheses above, there are $\alpha_0(\beta) > 0$ and $c > 0$ such that for $0 < \alpha \le \alpha_0(\beta)$, with probability tending to one in the patterns, the law $\mathcal Q_{\beta,N}$ of $m(\sigma) \in \mathbb{R}^p$ under $\mu_{\beta,N}$ satisfies

$$
\mathcal Q_{\beta,N}\Big( \bigcup_{\mu = 1}^{p} \bigcup_{s = \pm 1} B_{c\sqrt{\alpha}}\big(s\, a(\beta)\, e_\mu\big) \Big) \to 1 \qquad (N \to \infty) ,
$$

where $B_r(y)$ is the Euclidean ball of radius $r$ in $\mathbb{R}^p$ and $e_\mu$ the unit vectors; the $2p$ balls are the retrieval (Mattis) states. No claim is made here about how the mass splits among the balls in a given realization of the patterns.

## Depends on

None.

## Proof depends on

- [Hubbard–Stratonovich Gaussian representation of the Curie–Weiss model](../../../../StatisticalMechanics/renormalization-group-and-mean-field/curie-weiss-worked-capstone/curie-weiss-hubbard-stratonovich-representation.md)
- [Cramér's theorem in ℝᵈ](../../../../Probability/large-deviations/cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Hopfield Gibbs measure and the induced overlap distribution via a Hubbard-Stratonovich transform.
2. Concentration estimates for the induced measure using random-matrix bounds on the pattern matrix.
3. Localization of the overlap distribution near the Mattis states.

## Sources

- [A. Bovier and V. Gayrard, *The retrieval phase of the Hopfield model: a rigorous analysis of the overlap distribution*, Probab. Theory Related Fields 107 (1997), 61-98](https://doi.org/10.1007/s004400050077)
