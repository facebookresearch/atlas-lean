# Size-independent sample complexity of neural networks

Golowich, Rakhlin and Shamir bounded the Rademacher complexity of deep networks by products of Frobenius norms of the weight matrices, with only a square-root dependence on depth and no dependence on width.

**Theorem (Golowich–Rakhlin–Shamir, 2020).** Let $d \ge 1$ and let $\mathcal{H}_d$ be the class of scalar-valued networks $x \mapsto W_d\,\sigma(W_{d-1}\,\sigma(\cdots\sigma(W_1 x)))$, where $W_d$ is a row vector, $\sigma : \mathbb{R} \to \mathbb{R}$ is $1$-Lipschitz and positive-homogeneous ($\sigma(az) = a\sigma(z)$ for $a \ge 0$, as for the ReLU) applied coordinatewise, and the matrices satisfy $\|W_j\|_F \le M_F(j)$ for $j = 1, \ldots, d$. For every $m \ge 1$ and all $x_1, \ldots, x_m$ with $\|x_i\|_2 \le B$,

$$
\hat{\mathfrak{R}}_m(\mathcal{H}_d) = \mathbb{E}_\epsilon \sup_{h \in \mathcal{H}_d} \frac1m\sum_{i=1}^m \epsilon_i h(x_i) \le \frac{B\bigl(\sqrt{2\log(2)\, d} + 1\bigr)\prod_{j=1}^{d} M_F(j)}{\sqrt{m}} .
$$

The bound does not depend on the widths of the layers.

## Expansion

The proof peels one layer at a time inside an exponential moment: for $\lambda > 0$, bound $\mathbb{E}\exp\bigl(\lambda\sup_h \sum_i \epsilon_i h(x_i)\bigr)$. Using positive homogeneity, the supremum over $W_j$ with $\|W_j\|_F \le M_F(j)$ of the Euclidean norm of $\sum_i \epsilon_i\,\sigma(W_j g(x_i))$ reduces to a supremum over single rows, and a contraction inequality for the convex increasing function $t \mapsto e^{\lambda t}$ removes $\sigma$ at the cost of a factor $2$ per layer. After $d$ peelings one is left with $2^d\,\mathbb{E}\exp(\lambda M\|\sum_i \epsilon_i x_i\|)$, which is controlled by concentration of the Rademacher sum; taking logarithms and optimizing $\lambda$ turns the factor $2^d$ into the additive $\sqrt{2\log(2) d}$ term.

Key unstated prerequisites needed before this node is ready for formalization:

- Rademacher complexity and Talagrand-type contraction for convex increasing functions.
- Positive homogeneity of the activation and the reduction of a matrix supremum to a row supremum.
- Concentration of $\|\sum_i \epsilon_i x_i\|_2$ for bounded vectors.

## Depends on

- [Rademacher generalization bound for bounded function classes](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/rademacher-generalization-bound.md)

## Proof depends on

- [Rademacher generalization bound for bounded function classes](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/rademacher-generalization-bound.md)
- [Bartlett–Foster–Telgarsky spectrally normalized margin bound](../../generalization-bounds-and-concentration/pac-bayes-bounds/information-theoretic-generalization/spectrally-normalized-margin-bound-for-deep-networks.md)

## Sources

- N. Golowich, A. Rakhlin and O. Shamir, "Size-independent sample complexity of neural networks", Information and Inference: A Journal of the IMA 9(2) (2020), 473–504, [doi:10.1093/imaiai/iaz007](https://doi.org/10.1093/imaiai/iaz007) (Frobenius-norm Rademacher bound with square-root depth dependence).
