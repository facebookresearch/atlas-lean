# Supply-chain economy and exogenous network equilibrium

There are firms $N = \{0, 1, \dots, n\}$: firms $1, \dots, n$ produce differentiated intermediate goods and firm $0$ produces a final good sold to a representative household. Firm $i$ can produce with any input set $I_i \subseteq \{1, \dots, n\} \setminus \{i\}$, with output $y_i = F_i(I_i, A_i(I_i), L_i, X_i)$, where $L_i$ is labor, $X_i = (x_{ij})_{j \in I_i}$ are input quantities and $A_i(I_i)$ is a vector of productivity parameters. Each $F_i$ is [strictly quasi-concave](../../../consumer-theory/marshallian-demand/strict-quasiconcave-on.md) in the inputs $(L_i, X_i)$ with $L_i > 0$ (labor being essential, $F_i$ is $0$ when $L_i = 0$), has constant returns to scale in $(L_i, X_i)$, that is,

$$F_i(I_i, A_i(I_i), \lambda L_i, \lambda X_i) = \lambda F_i(I_i, A_i(I_i), L_i, X_i)$$

for every $\lambda \ge 0$, is increasing and continuous in labor, inputs and $A_i(I_i)$, and has labor essential: $F_i(I_i, A_i(I_i), 0, X_i) = 0$. Every firm can produce with labor alone, and $F_0(\emptyset, A_0(\emptyset), L_0) = L_0$. Technology $F_i(I_i, \cdot)$ is available only if, for each $j \in I_i$, firm $i$ and supplier $j$ pay fixed costs $c_{ij} \ge 0$ and $s_{ij} \ge 0$ in units of the final good. The household supplies $L$ units of labor inelastically and consumes the final good, which a competitive fringe can also produce one-for-one from labor, so the wage and the final-good price are both $1$. The household has a strictly increasing utility function and the budget constraint $Y = L + \sum_{i \in N}\varphi_i$, where $\varphi_i$ is firm $i$'s net profit (the source's $PY = wL + \sum_{i=0}^{n}\varphi_i$ with $w = P = 1$).

The page assumes strict quasi-concavity only where $L_i > 0$; the source states that $F_i$ "is strictly quasi-concave in inputs" (Section 2).

The links paid for form the *production network* $G$, a directed graph with an edge $ij$ from supplier $j$ to customer $i$. For each $ij \in G$ the pair agrees on a network-contingent two-part tariff $(p_{ij}(\tilde G), t_{ij}(\tilde G))$ for every network $\tilde G \ni ij$: $j$ delivers as many units as $i$ demands at unit price $p_{ij}$, against a lump-sum transfer $t_{ij}$ from $i$ to $j$. Firm $i$'s gross profit is

$$\pi_i(G) = \sum_{k : ki \in G} p_{ki}(G)\, x_{ki} - \sum_{j : ij \in G} p_{ij}(G)\, x_{ij} - L_i + \sum_{k : ki \in G} t_{ki}(G) - \sum_{j : ij \in G} t_{ij}(G),$$

with sales to the household in place of the first sum for firm $0$, and its net profit subtracts the fixed costs it paid. The contract of the pair $ij$ is the generalized Nash bargaining solution

$$(p_{ij}(G), t_{ij}(G)) \in \operatorname{arg\,max}_{(p_{ij}, t_{ij}) \in O_{ij}(G)} \bigl[\pi_i(G) - \pi_i(G \setminus \{ij\})\bigr]^{\theta_i} \bigl[\pi_j(G) - \pi_j(G \setminus \{ij\})\bigr]^{\theta_j},$$

with bargaining powers $\theta_i, \theta_j > 0$, over the individually rational outcomes

$$O_{ij}(G) = \{(p_{ij}, t_{ij}) : \pi_i(G) \ge \pi_i(G \setminus \{ij\}),\ \pi_j(G) \ge \pi_j(G \setminus \{ij\})\},$$

taking all other contracts as given. If a pair does not agree, the other contracts are those of the network without that edge.

Given $G$, an *exogenous network equilibrium* is a collection of prices, transfers and quantities $x_{ij}(\tilde G)$, $y_i(\tilde G)$, $L_i(\tilde G)$, $Y(\tilde G)$ for every subnetwork $\tilde G \subseteq G$ such that, for every $\tilde G$:

1. at the contracted prices and transfers, firms minimize production costs while meeting their output obligations to customers, and the household maximizes utility subject to its budget constraint;
2. markets clear: $y_j(\tilde G) = \sum_{i : ij \in \tilde G} x_{ij}(\tilde G)$ for intermediate goods,

    $$y_0(\tilde G) = Y(\tilde G) + \sum_{ij \in \tilde G} (c_{ij} + s_{ij})$$

    for the final good, and $L = \sum_i L_i(\tilde G)$ for labor;

3. each contract $(p_{ij}(\tilde G), t_{ij}(\tilde G))$, $ij \in \tilde G$, solves the bargaining problem above in $\tilde G$, given all other contracts.

Because each disagreement point is the equilibrium of a network with one fewer edge, the definition is recursive in the number of links.

## Depends on

- [Strict quasiconcavity on a convex set](../../../consumer-theory/marshallian-demand/strict-quasiconcave-on.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and A. Tahbaz-Salehi, "The macroeconomics of supply chain disruptions", *Review of Economic Studies* 92(2):656–695, 2025 (advance access 10 April 2024), <https://doi.org/10.1093/restud/rdae038>: Section 2 (technologies (1), relationship-specific fixed costs, the household and the competitive fringe, timing, network-contingent two-part tariffs, profits (2)–(3), Nash bargaining (4)–(5)) and Section 3.1 (Definition 1 and market clearing).
