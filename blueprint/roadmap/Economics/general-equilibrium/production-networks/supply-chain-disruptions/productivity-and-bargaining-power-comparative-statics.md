# Productivity and bargaining power comparative statics

In the setting of [bargaining profits in an exogenous network](bargaining-profits-in-an-exogenous-network.md), with a fixed feasible network $G$, and with every firm's bargaining power positive:

**Theorem.**

1. If aggregate productivity is supermodular at the intensive margin, every firm's gross profit $\pi_k(G)$ is weakly increasing in each productivity vector $A_i(I_i)$.
2. If aggregate productivity is supermodular at the extensive margin, raising $\theta_i$ weakly increases $\pi_i(G)$ and weakly decreases $\pi_k(G)$ for every $k \ne i$.

## Depends on

- [Bargaining profits in an exogenous network](bargaining-profits-in-an-exogenous-network.md)

## Proof depends on

- [Bargaining profits in an exogenous network](bargaining-profits-in-an-exogenous-network.md)

## Proof sketch

A proof must:

- for part 1, apply intensive-margin supermodularity to each marginal contribution $A(G|_{T\cup\{k\}}) - A(G|_T)$ in the profit formula of [bargaining profits in an exogenous network](bargaining-profits-in-an-exogenous-network.md), with $G|_T \subseteq G|_{T\cup\{k\}}$, and use $\psi_k(T) \ge 0$;
- for part 2, differentiate $\theta_k\psi_k(T)$ in $\theta_i$ and sign the resulting combination of marginal contributions using extensive-margin supermodularity, as in the source's proof in the Online Appendix, which is not in the bank. In the two-supplier example of the source, the profit formula reduces to

    $$\pi_1 = \frac{\theta_1}{\theta_0 + \theta_1}(A(01) - A(\emptyset))L + \frac{\theta_1}{\theta_0 + \theta_1 + \theta_2}(A(01, 02) - A(01) - A(02) + A(\emptyset))L,$$

    which shows the role of the sign of the second difference.

## Sources

- D. Acemoglu and A. Tahbaz-Salehi, "The macroeconomics of supply chain disruptions", *Review of Economic Studies*, 2025, <https://doi.org/10.1093/restud/rdae038>: Section 3.3, Theorems 4 and 5, with proofs in the Online Appendix. Locators are to the working paper of October 2023, whose text was read, by PDF page; the published numbering was not checked. Page 16.
