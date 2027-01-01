# Uniform generator convergence of the Wright–Fisher chain with selection and mutation

Fix $\alpha \in \mathbb{R}$ and $\theta_1, \theta_2 \ge 0$, and let $X^{(M)}$ be the Wright–Fisher frequency chain with selection and mutation on $M$ gene copies with $s = \alpha / M$ and $u_i = \theta_i / (2M)$ (for all $M > \max(\lvert\alpha\rvert, \theta_1/2, \theta_2/2)$, so that $0 \le u_i \le 1$ and $s > -1$ and the transition below is well defined): from frequency $x$, mutation gives the [frequency after mutation](mutated-freq.md) $p'$, genic selection gives $p'' = (1 + s) p' / (1 + s p')$, and the next frequency is $k/M$ with $k \sim \mathrm{Bin}(M, p'')$; for $s = 0$ this is the chain whose [drift](integral-binomial-mutated-freq-drift.md) is the mutation drift. Then for every $f \in C^3[0, 1]$,

$$\sup_{x \in [0, 1]} \Bigl\lvert M\bigl(\mathbb{E}_x f(X^{(M)}_1) - f(x)\bigr) - \mathcal{L}_{\alpha, \theta} f(x) \Bigr\rvert \to 0 \qquad (M \to \infty),$$

with $\mathcal{L}_{\alpha, \theta} f = \frac{1}{2} x(1 - x) f'' + \bigl(\alpha x(1 - x) + \frac{1}{2}(\theta_1(1 - x) - \theta_2 x)\bigr) f'$. The convergence is uniform on $[0, 1]$, which is the hypothesis Trotter–Kato-type theorems need; it is not yet convergence of the processes.

## Depends on

- [Allele frequency after one generation of two-way mutation](mutated-freq.md)
- [Drift of the Wright–Fisher chain with mutation](integral-binomial-mutated-freq-drift.md)
- [One generation of haploid selection](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)
- [Binomial law as a probability measure](../../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Generator of the Wright–Fisher diffusion with selection and mutation](../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md)

## Proof depends on

- [Infinitesimal variance of the Wright–Fisher chain with mutation](integral-binomial-mutated-freq-sq.md)
- [The variance function x(1 − x) is 1-Lipschitz on the unit interval](../wright-fisher-diffusion-with-selection-and-mutat/abs-mul-one-sub-sub-le.md)
- [One Wright–Fisher generation as a Bernstein approximation](../construction-and-markov-properties-of-wright-fisher/diffusion-limit-of-the-wright-fisher-model/integral-binomial-eq-bernstein-approxima.md)
- [Fourth central moment bound for Bernstein weights](../../../../Analysis/approximation-theory/bernstein-approximation/bernstein-polynomials/fourth-moment-le.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [Continuous maps on a compact space are bounded](../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Wright–Fisher diffusion limit, generator form](../construction-and-markov-properties-of-wright-fisher/diffusion-limit-of-the-wright-fisher-model/tendsto-wf-generator.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 1, Section 6 and Chapter 10, Section 1.
- H. F. Trotter, Approximation of semi-groups of operators, *Pacific J. Math.* 8 (1958), 887–919 (the chain approximation hypothesis).
