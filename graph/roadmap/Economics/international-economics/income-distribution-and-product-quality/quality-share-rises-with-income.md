# Share of a quality rises with income above the average quality

In the [Fajgelbaum–Grossman–Helpman model](nested-logit-quality-model.md), fix any prices $p_j$ and suppose every $J_q$ ($q \in Q$) is nonempty. For an income $y \in \mathbb R$ let $\rho_q(y)$ be the fraction of consumers with income $y$ who buy a good of quality $q$, and $\rho_j(y) = \rho_{j|q}\,\rho_q(y)$ the fraction who buy variety $j \in J_q$, as in the model, and let

$$q_a(y) = \sum_{\omega \in Q}\omega\,\rho_\omega(y)$$

be the average quality bought by consumers with income $y$.

**Theorem.**

1. Each $\rho_q$ is differentiable on $\mathbb R$ and, for every variety $j \in J_q$,

    $$\frac{1}{\rho_j(y)}\frac{d\rho_j(y)}{dy} = \frac{1}{\rho_q(y)}\frac{d\rho_q(y)}{dy} = q - q_a(y).$$

    So $\rho_j$ is increasing at $y$ (positive derivative) if and only if $q > q_a(y)$.

2. If $Q = \{L, H\}$ with $L < H$, then $\rho_H$ is strictly increasing and $\rho_L$ is strictly decreasing on $\mathbb R$.


## Depends on

- [Fajgelbaum–Grossman–Helpman model of income distribution and product quality](nested-logit-quality-model.md)

## Proof depends on

- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section II.A, equation (5) and the definition of the average quality $q_a(y)$ on pp. 729–730 ("the fraction of individuals who purchase variety $j$ of quality $q$ rises with income if and only if $q > q_a(y)$"; with two quality levels, "the fraction of individuals who purchase high-quality products rises with income at all income levels"), and the demand (2)–(4) on p. 729. The published text states the identity. The page reads "rises with income" as a positive derivative at $y$, and adds the global monotonicity of part 2, which follows. Read in the published version.
