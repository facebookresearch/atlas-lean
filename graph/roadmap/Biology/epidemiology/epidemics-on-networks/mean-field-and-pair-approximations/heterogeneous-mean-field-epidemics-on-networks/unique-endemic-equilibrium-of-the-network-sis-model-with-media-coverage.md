# Unique endemic equilibrium of the network SIS model with media coverage

**Setting.** The [heterogeneous mean-field SIS model with media coverage](heterogeneous-mean-field-sis-model-with-media-coverage.md), with [degree](degree.md) classes $k = 1, \dots, n$, $n > 0$, degree probabilities $p(k) \ge 0$ with $\sum_k p(k) = 1$, $N > 0$ nodes, rates $\beta, \mu, a, \omega, \lambda > 0$ and baseline coverage $m_0 \ge 0$; edge-infection probability $\Theta = \langle k\rangle^{-1}\sum_k k\,p(k)\,i_k$, [prevalence](prevalence.md) $i = \sum_k p(k) i_k$ and threshold $R_0$. An *[endemic equilibrium](is-endemic-equilibrium.md)* is a [state](state.md) $(i_1, \dots, i_n, M)$ with every $i_k \in [0, 1]$ and $M \ge 0$, at which the vector field of the model vanishes and every $i_k > 0$.

**Theorem.**

1. If $R_0 > 1$, the model has exactly one endemic equilibrium $E^* = (i_1^*, \dots, i_n^*, M^*)$. At $E^*$, with $i^* = \sum_k p(k) i_k^*$ and $\Theta$ its edge-infection probability,

    $$M^* = \frac{m_0 + \omega N i^*}{\lambda}, \qquad i_k^* = \frac{a\beta\lambda k\Theta}{a\beta\lambda k\Theta + \mu(a\lambda + k m_0) + \mu k \omega N i^*}, \qquad i^* = \frac{(a\beta\lambda - a\beta\lambda\Theta - \mu m_0)\langle k\rangle\Theta}{a\mu\lambda + \mu\omega N\langle k\rangle\Theta};$$

    $\Theta$ satisfies $0 < \Theta < 1 - \mu m_0/(a\beta\lambda)$; and $\Theta$ is the unique positive solution of the self-consistency equation $\Theta = G(\Theta)$, where $G(\Theta)$ is obtained by substituting the formulas for $i_k^*$, with $i^*$ expressed through $\Theta$ as above, into $\langle k\rangle^{-1}\sum_k k\,p(k)\,i_k^*$.
2. If $R_0 \le 1$, the model has no endemic equilibrium.

## Sources

- Y. Wang, J. Cao, Z. Jin, H. Zhang, G.-Q. Sun, "Impact of media coverage on epidemic spreading in complex networks", *Physica A* 392(23) (2013) 5824–5835, Section 3.2, Eqs. (5)–(12), Theorem 3 and Remark 3, for the case $R_0 > 1$; the source does not state the case $R_0 \le 1$, which is derived here. <https://doi.org/10.1016/j.physa.2013.07.067>; open copy: <https://pmc.ncbi.nlm.nih.gov/articles/PMC7185856/>.
