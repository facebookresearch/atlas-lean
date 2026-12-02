# No diversified trade equilibrium near zero trade costs when the zero-cost solutions differ

In the setting of the [trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md), let $\lambda = (\lambda_L, \lambda_H)$ range over $(0, 1]^2$, where $\lambda_q = 1$ corresponds to $t_q = 0$. For each country $k$ let $\tilde n^k(\lambda) = (\tilde n^k_L(\lambda), \tilde n^k_H(\lambda))$ be the positive solution of the country-$k$ equations with break-even sales $x_q/(1 + \lambda_q)$. It is unique by the [unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md), applied with $f_q/(1 + \lambda_q)$ in place of $f_q$.

**Theorem.**

1. *(Derived.)* Suppose $\tilde n^R_q(1, 1) \ne \tilde n^P_q(1, 1)$ for some quality $q$. Then there is $\delta > 0$ such that for every $\lambda \in (1 - \delta, 1)^2$ (that is, all positive trade costs small enough) no trade equilibrium with incomplete specialization exists.
2. If $N^R = N^P$ and $G^R = G^P$, then $\tilde n^R(\lambda) = \tilde n^P(\lambda)$ for every $\lambda$.

**Proof.** The proof of part 1 uses the continuity of each map $\lambda \mapsto \tilde n^k(\lambda)$ on $(0, 1]^2$, which is not established here.

(1) Given that continuity, the ratio $\tilde n^R_q(\lambda)/\tilde n^P_q(\lambda)$ tends to $c^* = \tilde n^R_q(1, 1)/\tilde n^P_q(1, 1) \ne 1$ as $\lambda \to (1, 1)$. Put $\varepsilon = |\ln c^*|/2 > 0$ and choose $\delta \in (0, 1)$ with $|\ln(\tilde n^R_q/\tilde n^P_q)(\lambda)| > \varepsilon$ and $\lambda_q > e^{-\varepsilon}$ for all $\lambda \in (1 - \delta, 1]^2$. For such $\lambda$, $|\ln(\tilde n^R_q/\tilde n^P_q)| > \varepsilon > -\ln\lambda_q$, so the condition $\lambda_q < \tilde n^R_q/\tilde n^P_q < 1/\lambda_q$ of part 2 of the [trade-equilibrium theorem](trade-equilibrium-with-incomplete-specialization.md) fails, and no such equilibrium exists.

(2) The two countries' equations are then identical.

## Depends on

- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)

## Proof depends on

- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)
- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section IV, the positivity condition after (16) on p. 738 ("rarely satisfied when $\lambda_q$ is close to one"; a diversified equilibrium "fails to exist (generically) when transport costs are low") and fn. 20 (near $\lambda_q = 1$ the condition requires $\tilde n^R_q \approx \tilde n^P_q$, "which happens only under exceptional circumstances"; equal sizes and distributions give $\tilde n^R_q = \tilde n^P_q$). Part 1 is derived: it replaces "generically" and "exceptional circumstances" by the explicit hypothesis $\tilde n^R_q(1, 1) \ne \tilde n^P_q(1, 1)$, and $\delta$ is shown to exist but is not computed. The continuity used in the proof of part 1 is not established here. Read in the published version.
