# Cover–Gardner optimal storage capacity of a spherical perceptron storing binary patterns

The maximal number of random unbiased binary patterns that can be stabilized with margin $\kappa \ge 0$ by any spherical synaptic weight vector scales linearly with neuron count at the Cover–Gardner critical load $\alpha_c(\kappa)$, achieving $\alpha_c(0) = 2$.

**Theorem.** Let $\xi^{(1)}, \dots, \xi^{(p)} \in \{-1, +1\}^N$ be independent uniformly random binary patterns in the proportional scaling $p = \lfloor \alpha N \rfloor$ ($\alpha > 0$) as $N \to \infty$. Fix a stability margin $\kappa \ge 0$, and consider for a single neuron the Gardner volume of normalized weights $w \in \mathbb{R}^{N-1}$ with $\|w\|_2 = \sqrt{N - 1}$ satisfying the $p$ margin inequalities

$$
\frac{\xi_i^{(\mu)}}{\sqrt{N - 1}}\sum_{j \ne i} w_j \xi_j^{(\mu)} \ge \kappa \qquad (\mu = 1, \dots, p).
$$

Define the *Gardner critical capacity*

$$
\alpha_c(\kappa) = \left(\int_{-\kappa}^{\infty} (z + \kappa)^2\, \frac{e^{-z^2/2}}{\sqrt{2\pi}}\, dz\right)^{-1}.
$$

At zero margin $\kappa = 0$, $\alpha_c(0) = 2$ is the asymptotic existence threshold for this binary ensemble: the probability that a stabilizing weight vector exists tends to $1$ for $\alpha < 2$ and to $0$ for $\alpha > 2$. Cover's count for patterns in general position does not by itself give this, because random binary patterns need not be in general position and the inequalities here are weak. For a positive margin $\kappa > 0$, let $V_N$ be the Gardner volume as a fraction of the area of the sphere, and for a cutoff $M > 0$ let $L_{M,N-1}(V_N) = \ln\max\{V_N, e^{-M(N-1)}\}$ be its [lower-truncated logarithm](gardner-truncated-logarithm.md). Shcherbina and Tirozzi (2003, Theorem 3) prove a statement about this truncated logarithm. For $\alpha < \alpha_c(\kappa)$ and every sufficiently large fixed $M$, $\mathbb{E}[N^{-1}L_{M,N-1}(V_N)]$ converges to Gardner's replica-symmetric formula as $N \to \infty$. For $\alpha > \alpha_c(\kappa)$ its limit is $-\infty$ when first $N \to \infty$ and then $M \to \infty$. The truncation cannot be dropped: as soon as $p \ge 2$, $V_N = 0$ with positive probability, so $\mathbb{E}[N^{-1}\ln V_N] = -\infty$ also for $\alpha < \alpha_c(\kappa)$.

## Depends on

- [Binary Hopfield associative memory network and Lyapunov energy](binary-hopfield-network-and-energy.md)
- [Lower-truncated logarithm for Gardner volume](gardner-truncated-logarithm.md)

## Proof depends on


- [Binary Hopfield associative memory network and Lyapunov energy](binary-hopfield-network-and-energy.md)
- [Gaussian-smoothed Gardner Hamiltonian](gardner-smoothed-hamiltonian.md)
- [Partition-function increment for inserting one pattern](gardner-cavity-partition-increment.md)

## Expansion

1. Prove Cover’s exact count $C(p,N)=2\sum_{k=0}^{N-1}\binom{p-1}{k}$ for homogeneous linear dichotomies of $p$ points in general position in $\mathbb R^N$. Separately justify the sharp zero-margin threshold $\alpha_c(0)=2$ for the stated binary ensemble and non-strict feasibility convention; the general-position count alone does not establish that application.
2. Complete the positive-margin argument. The Gaussian smoothing and one-pattern increment do not establish order-parameter concentration, the cavity equations, the variational limit, or removal of the smoothing on the sphere. A convex-feasibility dual with Gordon’s Gaussian comparison is an alternative route to a feasibility threshold, not by itself a proof of the volume formula. Follow Theorem 3 in using the lower-truncated logarithm, and take the dimension limit before removing the cutoff above criticality. At positive margin with at least two patterns, opposite effective patterns occur with positive probability and force zero volume, so the untruncated expected log-volume is already minus infinity below criticality.
3. Establish rowwise feasibility for zero-diagonal recurrent binary threshold networks without a symmetry constraint. Use it and the single-row feasibility threshold to prove the probabilistic storage upper bound under the stated normalization and margin assumptions, addressing strict versus non-strict feasibility. State separately what is known and what remains open for the capacity under the symmetry constraint $W=W^\top$.

## Sources

- T. M. Cover, "Geometrical and statistical properties of systems of linear inequalities with applications in pattern recognition," *IEEE Transactions on Electronic Computers* EC-14(3) (1965), 326–334. <https://doi.org/10.1109/PGEC.1965.264137>
- E. Gardner, "The space of interactions in neural network models," *Journal of Physics A: Mathematical and General* 21(1) (1988), 257–270. <https://doi.org/10.1088/0305-4470/21/1/030>
- M. Shcherbina and B. Tirozzi, "Rigorous solution of the Gardner problem," *Communications in Mathematical Physics* 234(3) (2003), 383–422, Theorem 3. <https://doi.org/10.1007/s00220-002-0783-3>
