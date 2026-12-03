# Sales in a distorted equilibrium

In a [distorted equilibrium](distorted-equilibrium.md) with every $Q_i > 0$:

**Theorem.** $I - \Omega$ is invertible, and the sales vector is

$$\gamma^{\top} = \frac{\beta^{\top}(I - \Omega)^{-1}}{\beta^{\top}(I - \Omega)^{-1}\omega^L}.$$

**Proof.** Since price equals unit cost,

$$P_iQ_i = \sum_j(1 + \chi_{ij})P_jM_{ij} + (1 + \chi^L_i)WL_i \ge \sum_jP_jM_{ij} + WL_i.$$

So $\sum_j\omega_{ij} + \omega^L_i \le 1$. Here $\omega^L_i > 0$, because $W > 0$ and labor is essential. Hence $\Omega \ge 0$ has row sums below one, and $I - \Omega$ is invertible with $(I - \Omega)^{-1} = \sum_n\Omega^n \ge I$.

Multiplying market clearing $Q_j = Y_j + \sum_iM_{ij}$ by $P_j$ and writing $s_j = P_jQ_j$ gives $s_j = \beta_jY + \sum_i\omega_{ij}s_i$. That is, $s^{\top} = Y\beta^{\top}(I - \Omega)^{-1}$. Labor income is

$$WL = \sum_iWL_i = \sum_i\omega^L_is_i = Y\beta^{\top}(I - \Omega)^{-1}\omega^L.$$

This is positive, since $\beta \ge 0$ with $\sum_j\beta_j = 1$, $(I - \Omega)^{-1} \ge I$ and $\omega^L > 0$. Dividing $s$ by $WL$ gives the formula. ∎

## Depends on

- [Distorted equilibrium](distorted-equilibrium.md)

## Proof depends on

None.

## Sources

- E. Liu, "Industrial policies in production networks", *The Quarterly Journal of Economics* 134(4):1883–1948, 2019, <https://doi.org/10.1093/qje/qjz024>: Section 3, Lemma 1 and equation (15), with its proof in Appendix A.1. Locators are to the working paper draft of October 2017, whose text was read; the published numbering was not checked. Pages 14 and 54.
