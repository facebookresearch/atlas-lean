# Greatest equilibrium networks and shocks

In the [supply-chain economy](supply-chain-economy-and-exogenous-network-equilibrium.md), suppose every firm's bargaining power is positive and aggregate productivity is supermodular at the extensive margin, as defined in [aggregate productivity and endogenous network equilibrium](aggregate-productivity-and-endogenous-network-equilibrium.md).

**Theorem.**

1. An endogenous network equilibrium exists. Equilibrium networks form a lattice under inclusion, so there is a greatest equilibrium network containing all others, and aggregate output and every firm's net profit are highest there.
2. In the greatest equilibrium, any increase in a fixed cost $c_{ij}$ or $s_{ij}$ weakly shrinks the set of equilibrium links, and weakly decreases every firm's net profit and aggregate output.
3. If aggregate productivity is also supermodular at the intensive margin, the same holds in the greatest equilibrium for any decrease in a productivity vector $A_i(I_i)$.
4. There is a greatest efficient production network $G^{\mathrm{eff}}$, and the greatest equilibrium network $G^*$ satisfies $G^* \subseteq G^{\mathrm{eff}}$.
5. Efficient aggregate output $Y^{\mathrm{eff}}$ is continuous in productivities and fixed costs.

## Depends on

- [Aggregate productivity and endogenous network equilibrium](aggregate-productivity-and-endogenous-network-equilibrium.md)

## Proof depends on

- [Expanding the network raises every firm's gross profit](expanding-the-network-raises-every-firm-s-gross-profit.md)
- [Productivity and bargaining power comparative statics](productivity-and-bargaining-power-comparative-statics.md)

## Proof sketch

A proof must:

- for parts 1–3, show that the link-formation game is supermodular: by [expanding the network raises every firm's gross profit](expanding-the-network-raises-every-firm-s-gross-profit.md), each firm's payoff has increasing differences between its own links and others' links. Then apply Tarski's theorem and the monotone comparative statics of Milgrom and Roberts (1990), with fixed costs and productivities entering as parameters with the right monotonicity;
- for part 4, show that the planner's objective $A(G)L - \sum_{ij \in G}(c_{ij} + s_{ij})$ is supermodular in $G$, so the efficient networks form a lattice. Compare first-order link incentives: each firm captures only part of a link's contribution while bearing its full cost (hold-up), so equilibrium links are efficient links;
- for part 5, use that $Y^{\mathrm{eff}}$ is a maximum over finitely many networks of functions continuous in the parameters.

The source's Theorem 10(b), that equilibrium output generically changes discontinuously whenever the equilibrium network changes, needs a precise genericity notion and is held in the inventory.

## Sources

- D. Acemoglu and A. Tahbaz-Salehi, "The macroeconomics of supply chain disruptions", *Review of Economic Studies*, 2025, <https://doi.org/10.1093/restud/rdae038>: Section 4.1, Theorems 6–8; Section 4.2, Lemma 1, Theorem 9, Example 3 and Theorem 10(a); proofs in Appendix A and the Online Appendix. Locators are to the working paper of October 2023, whose text was read, by PDF page; the published numbering was not checked. Pages 17–21 and 36–42.
