# Rademacher penalties and structural risk minimization

Penalizing empirical risk by the Rademacher complexity of each class in a hierarchy gives data-dependent structural risk minimization with an oracle inequality matching the best complexity-approximation tradeoff.

Let $\mathcal{F}_1 \subseteq \mathcal{F}_2 \subseteq \dots$ be classes of measurable functions $f : \mathcal{Z} \to [0,1]$ (losses of hypotheses), $Z_1, \dots, Z_n$ i.i.d. from $P$, $P_n$ the empirical measure, and $\hat R_n(\mathcal{F}_k) = \mathbb{E}_\varepsilon\sup_{f \in \mathcal{F}_k}\frac1n\sum_i\varepsilon_if(Z_i)$ the empirical Rademacher complexity, for independent fair signs $\varepsilon_i$ independent of the sample (with measurable suprema). Fix $\delta \in (0,1)$ and $\eta \ge 0$; let the measurable selections $\hat f_k \in \mathcal{F}_k$ satisfy $P_n\hat f_k \le \inf_{\mathcal{F}_k}P_n f + \eta$ and let $\hat k$ minimize

$$
P_n\hat f_k + \operatorname{pen}_k, \qquad \operatorname{pen}_k = 2\hat R_n(\mathcal{F}_k) + 3\sqrt{\frac{\log(4k^{2}/\delta)}{2n}} .
$$

**Theorem (Rademacher penalties; Koltchinskii).** With probability at least $1 - \delta$,

$$
P\hat f_{\hat k} \le \inf_{k \ge 1}\Big( \inf_{f \in \mathcal{F}_k}Pf + 2\hat R_n(\mathcal{F}_k) + 4\sqrt{\frac{\log(4k^{2}/\delta)}{2n}} \Big) + \eta .
$$

Thus the data-dependent Rademacher penalty adapts to the unknown complexity of the classes, with an oracle inequality matching any a priori penalty of the same order.

## Expansion

For each $k$ apply bounded differences once, to the single function $\sup_{f \in \mathcal{F}_k}(Pf - P_nf) - 2\hat R_n(\mathcal{F}_k)$ of the sample. It changes by at most $3/n$ when one point changes, and its mean is at most $0$ by symmetrization. So with probability at least $1 - \delta/(4k^2)$, every $f \in \mathcal{F}_k$ has $Pf \le P_nf + 2\hat R_n(\mathcal{F}_k) + 3\sqrt{\log(4k^2/\delta)/(2n)}$. For a fixed near-minimizer $f_k^\star$ of $Pf$ over $\mathcal{F}_k$, $P_nf_k^\star \le Pf_k^\star + \sqrt{\log(4k^2/\delta)/(2n)}$, again with probability at least $1 - \delta/(4k^2)$. The two events together cost $\delta/(2k^2)$ for each $k$, so by $\sum_k 1/k^2 \le 2$ the total failure probability is at most $\delta$, and chaining the inequalities through the selection rule yields the oracle inequality. A good expansion adds pages for the empirical Rademacher deviation bound and the weighted union bound over a hierarchy.

## Depends on

- [Rademacher generalization bound for bounded function classes](../../rademacher-and-margin-bounds/rademacher-generalization-bound.md)
- [Nonuniform learnability and structural risk minimization](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/nonuniform-learnability-and-structural-risk-minimization.md)

## Proof depends on

- [Rademacher generalization bound for bounded function classes](../../rademacher-and-margin-bounds/rademacher-generalization-bound.md)
- [Concentration of the uniform deviation](../../bounded-differences-uniform-deviation.md)
- [Double-sample symmetrization: ghost samples and coordinate swaps](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/double-sample-symmetrization.md)

## Sources

- Vladimir Koltchinskii, *Rademacher penalties and structural risk minimization*, IEEE Transactions on Information Theory 47(5) (2001), Theorem 1 and Section 3 (Rademacher penalties and oracle inequality). <https://doi.org/10.1109/18.930926>
