# Rademacher penalties and structural risk minimization

Penalizing empirical risk by the Rademacher complexity of each class in a hierarchy gives data-dependent structural risk minimization with an oracle inequality matching the best complexity-approximation tradeoff.

Let $\mathcal{F}_1 \subseteq \mathcal{F}_2 \subseteq \dots$ be classes of measurable functions $f : \mathcal{Z} \to [0,1]$ (losses of hypotheses), $Z_1, \dots, Z_n$ i.i.d. from $P$, $P_n$ the empirical measure, and $\hat R_n(\mathcal{F}_k) = \mathbb{E}_\varepsilon\sup_{f \in \mathcal{F}_k}\frac1n\sum_i\varepsilon_if(Z_i)$ the empirical Rademacher complexity (with measurable suprema). Fix $\delta \in (0,1)$ and $\eta \ge 0$; let $\hat f_k \in \mathcal{F}_k$ satisfy $P_n\hat f_k \le \inf_{\mathcal{F}_k}P_n f + \eta$ and let $\hat k$ minimize

$$
P_n\hat f_k + \operatorname{pen}_k, \qquad \operatorname{pen}_k = 2\hat R_n(\mathcal{F}_k) + 3\sqrt{\frac{\log(4k^{2}/\delta)}{2n}} .
$$

**Theorem (Rademacher penalties; Koltchinskii).** With probability at least $1 - \delta$,

$$
P\hat f_{\hat k} \le \inf_{k \ge 1}\Big( \inf_{f \in \mathcal{F}_k}Pf + 2\hat R_n(\mathcal{F}_k) + 4\sqrt{\frac{\log(4k^{2}/\delta)}{2n}} \Big) + \eta .
$$

Thus the data-dependent Rademacher penalty adapts to the unknown complexity of the classes, with an oracle inequality matching any a priori penalty of the same order.

## Expansion

For each $k$, with probability at least $1 - \delta/(2k^2)$, every $f \in \mathcal{F}_k$ has $Pf \le P_nf + 2\hat R_n(\mathcal{F}_k) + 3\sqrt{\log(4k^2/\delta)/(2n)}$ (symmetrization plus bounded differences for both the uniform deviation and $\hat R_n$), and for a fixed near-minimizer $f_k^\star$ of $Pf$ over $\mathcal{F}_k$, $P_nf_k^\star \le Pf_k^\star + \sqrt{\log(4k^2/\delta)/(2n)}$. A union bound over $k$ with $\sum_k 1/k^2 \le 2$ gives total failure probability at most $\delta$, and chaining the inequalities through the selection rule yields the oracle inequality. A good expansion adds pages for the empirical Rademacher deviation bound and the weighted union bound over a hierarchy.

## Depends on

- [Rademacher generalization bound for bounded function classes](../../rademacher-and-margin-bounds/rademacher-generalization-bound.md)
- [Nonuniform learnability and structural risk minimization](../../../pac-learning/nonuniform-learnability-and-structural-risk-minimization.md)

## Proof depends on

- [Rademacher generalization bound for bounded function classes](../../rademacher-and-margin-bounds/rademacher-generalization-bound.md)
- [Concentration of the uniform deviation](../../bounded-differences-uniform-deviation.md)
- [Double-sample symmetrization: ghost samples and coordinate swaps](../../../pac-learning/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/double-sample-symmetrization.md)

## Sources

- Vladimir Koltchinskii, *Rademacher penalties and structural risk minimization*, IEEE Transactions on Information Theory 47(5) (2001), Theorem 1 and Section 3 (Rademacher penalties and oracle inequality). <https://doi.org/10.1109/18.930926>
