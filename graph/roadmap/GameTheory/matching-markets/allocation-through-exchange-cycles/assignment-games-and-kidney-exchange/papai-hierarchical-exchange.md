# Strategyproof assignment by hierarchical exchange

A rule for allocating indivisible objects without money is group strategy-proof, Pareto efficient and reallocation-proof exactly when it is a hierarchical exchange rule.

**Setting.** Finite sets of agents and objects; each agent has a strict preference over objects and receiving nothing and gets at most one object. A hierarchical exchange rule fixes an inheritance structure: initially each object is owned by an agent, owners trade by top trading cycles, and when an owner leaves, ownership of her remaining objects passes to the next agent in a fixed object-specific inheritance order that may depend on which objects and agents have left. A rule is reallocation-proof if no two agents can jointly misreport and swap their assigned objects to make both weakly better off and at least one strictly better off than under truth, with each agent's assignment unchanged from truth if only that agent submits the proposed misreport.

**Theorem (Papai 2000).** A rule is group strategy-proof, Pareto efficient and reallocation-proof if and only if it is a hierarchical exchange rule.

## Expansion

- Show each hierarchical exchange rule is group strategy-proof, efficient and reallocation-proof by the top-trading-cycles argument applied round by round.
- Conversely, recover the initial ownership from which agent receives each object when she ranks it first.
- Recover the inheritance structure inductively and show the rule must coincide with the associated hierarchical exchange rule.

## Depends on

- [House allocation and trading-cycles mechanisms](../trading-cycles/house-allocation-and-trading-cycles-mechanisms.md)

## Proof depends on

None.

## Sources

- [Papai, Strategyproof Assignment by Hierarchical Exchange, Econometrica 68 (2000), 1403-1433](https://doi.org/10.1111/1468-0262.00166)
