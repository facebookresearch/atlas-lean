# Equilibrium cascades and exit centrality

Under the hypotheses of [entry shifts supplier and consumer centrality](entry-shifts-supplier-and-consumer-centrality.md), with free entry and $\Lambda$ as in [entry at the edges of the network](entry-at-the-edges-of-the-network.md), assume $I - \Lambda$ is invertible. Write $\Psi_2$ for the matrix of derivatives $\partial\tilde\alpha/\partial\log M$.

**Theorem.**

1. The equilibrium response of the masses of firms to a fixed-cost shock is

    $$\frac{d\log M}{d\log f_k} = -(I - \Lambda)^{-1}\Bigl(e_k - \mathbf 1\,\frac{d\log(P_c^{\sigma}C)}{d\log f_k}\Bigr),$$

    a network term $-\sum_t \Lambda^t e_k$ plus a common general-equilibrium term.

2. The vector $g$ of derivatives $g_k = \partial\log C/\partial\log f_k$ is proportional to $\beta^{\top}\Psi_2(I - \Lambda)^{-1}$:

$$g^{\top} = -\frac{1}{\sigma - 1}\,\frac{1}{\beta^{\top}\tilde\alpha + \beta^{\top}\Psi_2(I - \Lambda)^{-1}\mathbf 1}\,\beta^{\top}\Psi_2(I - \Lambda)^{-1}.$$

3. Relative effects satisfy

    $$\frac{\partial\log C/\partial\log f_k}{\partial\log C/\partial\log f_j} = \frac{g_k}{g_j}$$

    and

$$\frac{\partial\log C/\partial\log z_k}{\partial\log C/\partial\log z_j} = \frac{\bigl(\beta^{\top}\Psi_2(I - \Lambda)^{-1}\operatorname{diag}(\tilde\alpha)^{-1} + \beta^{\top}\bigr)\Psi^d\alpha_k e_k}{\bigl(\beta^{\top}\Psi_2(I - \Lambda)^{-1}\operatorname{diag}(\tilde\alpha)^{-1} + \beta^{\top}\bigr)\Psi^d\alpha_j e_j}$$

4. $g_k \to 0$ as $\varepsilon_k \to \infty$.

The source calls $g$ the exit centrality; [GDP with Cobb–Douglas industries and entry](gdp-with-cobb-douglas-industries-and-entry.md) uses the opposite sign.

## Depends on

- [Entry at the edges of the network](entry-at-the-edges-of-the-network.md)

## Proof depends on

- [Profits in terms of supplier and consumer centrality](profits-in-terms-of-supplier-and-consumer-centrality.md)
- [Entry shifts supplier and consumer centrality](entry-shifts-supplier-and-consumer-centrality.md)

## Proof sketch

A proof must:

- differentiate the free-entry conditions from [profits in terms of supplier and consumer centrality](profits-in-terms-of-supplier-and-consumer-centrality.md),

    $$\frac{\mu_k - 1}{\mu_k}\frac{1}{M_k}P_c^{\sigma}C\,\tilde\beta_k\tilde\alpha_k = f_k,$$

    in $\log f_k$, using $\Lambda$ for the centralities, to get part 1;

- write $\log C$ through the price index $P_c^{1-\sigma} = \beta^{\top}\tilde\alpha$ (at $w = 1$), and chain the derivatives of $\tilde\alpha$ and $M$, for part 2;
- add the intensive-margin effect of $z$ through $\operatorname{diag}(\tilde\alpha)^{-1}\Psi^d\alpha_k$ for part 3;
- show that the factor $(\sigma - 1)/(\varepsilon_k - 1)$ in the derivatives of entry shifts supplier and consumer centrality drives part 4.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Section 5.4.4, Propositions 5.7–5.9 and the corollary on perfectly competitive industries. Locators are to the working paper in the Society for Economic Dynamics 2016 Meeting Papers (no. 402), whose numbering differs from the published article; the published wording may differ. Pages 25–27. Also the published Supplementary Material, Appendix B, proofs of Propositions 1 and 2.
