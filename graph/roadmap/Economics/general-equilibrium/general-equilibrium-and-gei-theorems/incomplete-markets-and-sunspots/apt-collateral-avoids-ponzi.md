# Araujo-Pascoa-Torres-Martinez collateral avoids Ponzi schemes

In infinite-horizon incomplete markets where every promise is backed by durable collateral, equilibrium exists without debt constraints or transversality conditions: collateral alone rules out Ponzi schemes.

**Setting.** An infinite event tree with finitely many successors per node, $L$ goods per node some of which are durable with depreciation, households with endowments in $\mathbb{R}^L_{++}$ at every node, uniformly bounded aggregate endowments, and utilities $\sum_{\xi}u^h(\xi,x^h(\xi))$ with each $u^h(\xi,\cdot)$ continuous, concave, strictly increasing, and with finite total utility of aggregate endowments. Each asset sold at node $\xi$ promises a bundle at successor nodes and must be backed by a fixed bundle $C_j(\xi)\in\mathbb{R}^L_+\setminus\{0\}$ of durable goods held by the seller; delivery equals

$$
\min\big\{\text{spot value of the promised bundle},\ \text{spot value of the depreciated collateral bundle}\big\}\quad\text{at the successor node}.
$$

**Theorem (Araujo, Pascoa and Torres-Martinez 2002).** A competitive equilibrium exists in which households face only the collateral requirements, with no explicit debt constraint and no transversality condition.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Prove existence in truncated economies with finitely many dates, with collateral bounding short sales node by node.
- Derive bounds on prices and allocations uniform in the truncation from finite total utility and bounded endowments.
- Pass to the limit along truncations and show individual optimality in the infinite economy: any Ponzi scheme would require unbounded collateral holdings, which are infeasible.

## Sources

- [Araujo, A., Pascoa, M. R. and Torres-Martinez, J. P. (2002). Collateral Avoids Ponzi Schemes in Incomplete Markets. Econometrica 70, 1613-1638.](https://doi.org/10.1111/1468-0262.00343)
