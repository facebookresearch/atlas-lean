# Kadanoff block-spin renormalization-group transformation

A Kadanoff block-spin renormalization transformation at scale $b > 1$ maps a translation-invariant interaction $K$ to an effective renormalized interaction $K' = \mathcal{R}_b(K)$ while preserving the partition function up to a smooth background free-energy density $g(K)$.

Let $d \ge 1$, let $b \in \mathbb{N}_{\ge 2}$ be an integer rescaling factor, and partition $\mathbb{Z}^d$ into disjoint cubic blocks $B_y = b y + \{0, \dots, b - 1\}^d$ indexed by $y \in \mathbb{Z}^d$. Let $\mathcal{K}$ be a Banach space of translation-invariant lattice coupling vectors $K = (K_\alpha)$ (such as nearest-neighbor, next-nearest-neighbor, and multispin couplings), and let $T(\sigma' \mid \sigma) = \prod_y P(\sigma'_y \mid \sigma_{B_y})$ be a local stochastic or deterministic block-spin kernel satisfying $\sum_{\sigma'_y} P(\sigma'_y \mid \sigma_{B_y}) = 1$ (examples include decimation, majority-rule spins, or normalized block-average spins).

A *Kadanoff block-spin renormalization-group (RG) map* $\mathcal{R}_b : \mathcal{D} \subset \mathcal{K} \to \mathcal{K}$ is defined on a domain $\mathcal{D}$ of interactions for which the pushed-forward Gibbs measure $\mu'(\sigma') = \sum_\sigma T(\sigma' \mid \sigma)\, \mu_K(\sigma)$ is represented by a renormalized interaction $K' = \mathcal{R}_b(K)$ and an analytic background free-energy shift $g_b(K)$ via

$$
\sum_{\sigma} T(\sigma' \mid \sigma)\, e^{-H_\Lambda(\sigma; K)} = e^{-|\Lambda|\, g_b(K)}\, e^{-H_{\Lambda / b}(\sigma'; \mathcal{R}_b(K))},
$$

so that the infinite-volume free-energy density $f(K)$ obeys the fundamental RG transformation law

$$
f(K) = g_b(K) + b^{-d}\, f\big(\mathcal{R}_b(K)\big),
$$

A point $K^* \in \mathcal{D}$ with $\mathcal{R}_b(K^*) = K^*$ is an *RG fixed point*.

## Remarks

- *Scaling assumption of block-spin RG.* For decimation-type kernels, where the block spins are original spins, the correlation length rescales as $\xi(\mathcal{R}_b(K)) = b^{-1}\, \xi(K)$, so a fixed point has $\xi(K^*) \in \{0, +\infty\}$. For a general local kernel this is the scaling assumption of block-spin renormalization, not a consequence of the definition.

## Depends on

- [Exact decimation renormalization group of the 1D Ising chain](../landau-ginzburg-and-critical-scaling/exact-1d-ising-decimation-rg-flow.md): exact 1D Ising decimation as a concrete soluble block-spin map
- [Critical exponents and Widom's scaling hypothesis](../landau-ginzburg-and-critical-scaling/critical-exponents-and-widom-scaling-hypothesis.md): free-energy density and correlation length

## Proof depends on

- [Exact decimation renormalization group of the 1D Ising chain](../landau-ginzburg-and-critical-scaling/exact-1d-ising-decimation-rg-flow.md): partition-function preservation and additive background term $g_b(K)$

## Sources

- L. P. Kadanoff, "Scaling laws for Ising models near $T_c$", *Physics Physique Fizika* 2 (1966), 263–272, [doi:10.1103/PhysicsPhysiqueFizika.2.263](https://doi.org/10.1103/PhysicsPhysiqueFizika.2.263).
- K. G. Wilson and J. Kogut, "The renormalization group and the $\epsilon$ expansion", *Physics Reports* 12 (1974), 75–199, §3, [doi:10.1016/0370-1573(74)90023-4](https://doi.org/10.1016/0370-1573(74)90023-4).
- J. Cardy, *Scaling and Renormalization in Statistical Physics*, Cambridge University Press, 1996, Chapter 3, §3.2, [doi:10.1017/CBO9781316036440](https://doi.org/10.1017/CBO9781316036440).
