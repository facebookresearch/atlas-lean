# Complete Radner equilibria and Arrow–Debreu equilibria correspond

For [complete Radner and Arrow–Debreu equilibria](complete-radner-and-arrow-debreu-equilibria.md):

1. If a $(B, S)$-market and consumptions $(\hat C^m)$ form a complete Radner equilibrium with equivalent martingale measure $Q$ and density process $Z$ of $Q$ under $P$, then $\mathcal P = Z/B$ satisfies $E[\mathcal P_1\Psi] = 1$, and $(\mathcal P, (\hat C^m))$ is an Arrow–Debreu equilibrium.
2. Conversely, let $(\mathcal P, (\hat C^m))$ be an Arrow–Debreu equilibrium with $E[\mathcal P_1\Psi] = 1$, let $Q$ have density process $Z_t = E[\mathcal P_1\Psi \mid \mathcal F_t]$ under $P$, set $B = Z/\mathcal P$, and suppose the $Q$-martingale $S$ with terminal value $S^j_1 = \Theta^j/B_1 + \int_0^1 \theta^j_u/B_u\,du$ is well defined. If the $(B, S)$-market is complete, then it forms a complete Radner equilibrium with $(\hat C^m)$.

## Depends on

- [Complete Radner and Arrow–Debreu equilibria](complete-radner-and-arrow-debreu-equilibria.md)

## Proof

For an optional process $B > 0$, an optional nondecreasing process $C$ and $Q \sim P$ with density process $Z$, the optional projection theorem applied to the nonnegative optional integrand $1/B$ gives

$$E_Q\Big[\int_0^1 \frac{dC_t}{B_t}\Big] = E\Big[Z_1\int_0^1 \frac{dC_t}{B_t}\Big] = E\Big[\int_0^1 \frac{Z_t}{B_t}\,dC_t\Big].$$

1. Here $\mathcal P_1\Psi = Z_1\Psi/B_1 = Z_1$ because $B_1 = \Psi$, so $E[\mathcal P_1\Psi] = E[Z_1] = 1$. By the identity with $\mathcal P = Z/B$, for every $C \in \mathcal C$ the quantities $E_Q[\int_0^1 dC_t/B_t]$ and $E[\int_0^1 \mathcal P_t\,dC_t]$ coincide, and likewise for $I^m$ and $\hat C^m$. Hence the integrability conditions, the budget equations and the sets of competing consumptions are the same in the two definitions, and with the clearing condition $(\mathcal P, (\hat C^m))$ is an Arrow–Debreu equilibrium.
2. Here $Z_1 = \mathcal P_1\Psi$, and $B = Z/\mathcal P$ is optional and positive with $B_1 = Z_1/\mathcal P_1 = \Psi$, while $Z/B = \mathcal P$. The same identity again identifies the two families of budget conditions, and the $(B, S)$-market is complete by assumption, so the Radner conditions follow from the Arrow–Debreu conditions.

## Sources

- D. Kramkov, "Existence of an endogenously complete equilibrium driven by a diffusion", *Finance and Stochastics* 19(1):1–22, 2015, <https://doi.org/10.1007/s00780-014-0250-y>, read from arXiv:1304.3516v2, whose arXiv comment states that it was made identical to the version accepted by the journal: Section 2, Lemmas 2.4 and 2.5 and the identities stated after them.
