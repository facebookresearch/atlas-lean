# Firms without bargaining power earn zero gross profit

In the [supply-chain economy](supply-chain-economy-and-exogenous-network-equilibrium.md), let $G$ be a production network and $i \in N$ a firm with $\theta_i = 0$, and suppose every firm that is a supplier or a customer of $i$ in $G$ has positive bargaining power.

**Theorem.** In every exogenous network equilibrium for $G$, firm $i$'s gross profit is $\pi_i(G) = 0$.

**Proof.**

- *One link at a time.* Let $G' \subseteq G$ and let $e \in G'$ be a link between $i$ and a firm $j$, with $j$ either the supplier or the customer. Then $\theta_j > 0$. With $\theta_i = 0$, the bargaining problem for $e$ in $G'$ maximizes $\bigl[\pi_j(G') - \pi_j(G'\setminus\{e\})\bigr]^{\theta_j}$ over the individually rational outcomes.

    Suppose $\pi_i(G') > \pi_i(G'\setminus\{e\})$. Change the lump-sum transfer of $e$ by a small $\delta > 0$ in $j$'s favor, keeping its unit price and all other contracts. This lowers $\pi_i(G')$ by $\delta$ and raises $\pi_j(G')$ by $\delta$, and leaves all quantities unchanged. For $\delta$ small, both firms remain individually rational. Since $\theta_j > 0$, the objective strictly increases, which contradicts optimality. Hence $\pi_i(G') = \pi_i(G'\setminus\{e\})$.

- *Removing all links of $i$.* The equilibrium specifies contracts and quantities on every subnetwork of $G$, and every link of $i$ in a subnetwork of $G$ joins $i$ to a firm with positive bargaining power. Removing the links of $i$ one at a time therefore gives $\pi_i(G) = \pi_i(G_0)$, where $G_0$ is $G$ without the links involving $i$.
- *No links.*
    - If $i \ne 0$, then in $G_0$ firm $i$ has no customers, so market clearing gives $y_i(G_0) = 0$. Cost minimization then gives $L_i(G_0) = 0$, and with no transfers, $\pi_i(G_0) = 0$.
    - If $i = 0$, firm $0$ has no suppliers in $G_0$. By the model, $F_0(\emptyset, A_0(\emptyset), L_0) = L_0$, so $y_0(G_0) = L_0(G_0)$. The competitive fringe makes the wage and the final-good price both $1$, and firm $0$'s gross profit counts its sales to the household in place of sales to customers. So its revenue is $y_0(G_0)$, its labor cost is $L_0(G_0) = y_0(G_0)$, and with no transfers, $\pi_0(G_0) = 0$. ∎

## Depends on

- [Supply-chain economy and exogenous network equilibrium](supply-chain-economy-and-exogenous-network-equilibrium.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and A. Tahbaz-Salehi, "The macroeconomics of supply chain disruptions", *Review of Economic Studies*, 2025, <https://doi.org/10.1093/restud/rdae038>: Section 3.2, the discussion following Theorem 1 (a firm with no bargaining power makes zero profits). Locators are to the working paper of October 2023, whose text was read, by PDF page; the published numbering was not checked. Page 13.
