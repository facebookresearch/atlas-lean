# Decomposition into irreducible components

Let $\mu \preceq_C \nu$ be probability measures with finite first moment. Write $\{u_\mu < u_\nu\} = \bigcup_k I_k$ as a disjoint union of open intervals, $F = \mathbb R \setminus \bigcup_k I_k$, $\mu_k = \mu|_{I_k}$ and $\eta = \mu|_F$. Then there is exactly one decomposition $\nu = \sum_k \nu_k + \upsilon$ with $\mu_k \preceq_C \nu_k$ for every $k$ and $\eta \preceq_C \upsilon$; in it $\upsilon = \eta$ and each $(\mu_k, \nu_k)$ is irreducible with $\{u_{\mu_k} < u_{\nu_k}\} = I_k$. Every martingale plan $\pi$ from $\mu$ to $\nu$ decomposes uniquely as $\pi = \sum_k \pi_k + \pi_F$ with $\pi_k$ a martingale plan from $\mu_k$ to $\nu_k$, and $\pi_F$ is the image of $\eta$ under $x \mapsto (x, x)$.

The page assumes that $\mu$ and $\nu$ are probability measures; the source states the theorem for finite measures with finite first moment in convex order.

## Depends on

- [Finitely optimal sets, irreducible pairs and good functions](finitely-optimal-sets-irreducible-pairs-and-good-functions.md)

## Proof depends on

- [Martingale plans restricted to a component between contact points](martingale-plans-restricted-to-a-component.md)
- [Elementary relations in the convex order](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/elementary-relations-in-the-convex-order.md)
- [Strassen's theorem on the line](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/strassen-theorem-on-the-line.md)

## Proof

*Existence.* Fix a martingale plan $\pi$ (Strassen's theorem) and let $\nu_k$ and $\upsilon$ be the second marginals of $\pi_k = \pi|_{I_k \times \mathbb R}$ and $\pi_F = \pi|_{F \times \mathbb R}$. These restrictions are martingale plans, so $\mu_k \preceq_C \nu_k$ and $\eta \preceq_C \upsilon$.

*Uniqueness.* Given two decompositions $(\nu^i_k)_k, \upsilon^i$, $i = 1, 2$, the sums of martingale plans from $\mu_k$ to $\nu^i_k$ and from $\eta$ to $\upsilon^i$ (Strassen's theorem; additivity in the elementary relations) are martingale plans $\pi^i$ from $\mu$ to $\nu$. Since the $\mu_k$ live on the disjoint $I_k$, $\nu^i_k$ is the second marginal of $\pi^i|_{I_k \times \mathbb R}$, which by the component lemma does not depend on the plan. So $\nu^1_k = \nu^2_k$ and $\upsilon^1 = \nu - \sum_k \nu^1_k = \upsilon^2$.

*Properties.* By the component lemma, $\nu_k$ lives on $\bar I_k$, and $u_{\nu_k} - u_{\mu_k}$ is $0$ off $I_k$ and $u_\nu - u_\mu$ on $I_k$. Summing over the disjoint $I_k$, $u_{\sum \nu_k} - u_{\sum \mu_k}$ equals $u_\nu - u_\mu$ on every $I_k$ and $0 = u_\nu - u_\mu$ on $F$. Hence $u_\upsilon = u_\nu - u_{\sum \nu_k} = u_\mu - u_{\sum \mu_k} = u_\eta$, so $\upsilon = \eta$, and $(\mu_k, \nu_k)$ is irreducible with $\{u_{\mu_k} < u_{\nu_k}\} = I_k$. Finally $\pi_F$ is a martingale plan from $\eta$ to $\eta$; for convex strictly convex $\varphi$ with linear growth, $\int \int \varphi\,d\pi_x\,d\eta = \int \varphi\,d\eta$ forces, by the equality case of Jensen's inequality, almost every conditional law to be the Dirac mass at $x$. The decomposition of $\pi$ is unique because the $\mu_k$ and $\eta$ live on disjoint sets.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix A.1, Theorem A.4 and its proof.
