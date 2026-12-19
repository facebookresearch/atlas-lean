# Saakian–Hu exact solution of the Eigen quasispecies model for general landscapes

For Eigen's quasispecies model on long binary sequences with fitness depending only on the overlap with a master sequence, Saakian and Hu obtained the mean fitness exactly as the maximum of an explicit variational expression in the overlap.

Let types be binary sequences of length $L$, let replication and degradation rates of a sequence with overlap $x = 1 - 2d/L \in [-1,1]$ with the master sequence ($d$ the Hamming distance) be $f(x)$ and $D(x)$ with $f > 0$ and $D \ge 0$ continuous, let each site be miscopied with probability $\gamma/L$, and consider the Eigen model as $L \to \infty$.

**Theorem (Saakian and Hu, 2006).** Under the hypotheses above, the equilibrium mean fitness converges to

$$
R = \max_{x \in [-1,1]}\Big[f(x)\,e^{-\gamma(1 - \sqrt{1 - x^2})} - D(x)\Big],
$$

the maximiser $x_c$ being the overlap that dominates the variational problem, which in general differs from the mean overlap of the equilibrium population, computed separately by the authors. Whether the maximiser jumps as $\gamma$ increases depends on the landscape: it does for sharply peaked landscapes but not for a constant one.

## Depends on

None.

## Proof depends on

- [Varadhan's integral lemma](../../../../Probability/large-deviations/varadhan-s-integral-lemma/tendsto-log-lintegral-exp.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Eigen model with permutation-invariant replication and degradation rates.
2. Large-$L$ variational formula for the mean fitness via a Laplace-type principle.
3. Maximiser versus population mean overlap, and landscape-dependent thresholds.

## Sources

- [D. B. Saakian and C.-K. Hu, *Exact solution of the Eigen model with general fitness functions and degradation rates*, Proc. Natl. Acad. Sci. USA 103 (2006), 4935–4939](https://doi.org/10.1073/pnas.0504924103)
