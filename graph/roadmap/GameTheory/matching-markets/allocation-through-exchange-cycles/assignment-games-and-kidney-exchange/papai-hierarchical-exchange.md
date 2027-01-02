# Strategyproof assignment by hierarchical exchange

A rule for allocating indivisible objects without money is group strategy-proof, Pareto efficient and reallocation-proof exactly when it is a hierarchical exchange rule.

**Setting.** Finite nonempty sets of agents and objects; each agent has a strict preference over the objects, prefers every object to receiving nothing and gets at most one object. A hierarchical exchange rule fixes an inheritance tree for every object $a$. This is a rooted tree with an agent at every node and an object other than $a$ on every edge; no agent and no object occurs twice on a path from the root, and as long as a path leaves out an agent, its last node has exactly one edge for every object other than $a$ that is not on the path yet. The agent at the root owns $a$ at the start. Owners trade by top trading cycles, and when an owner leaves with an object $b$, ownership of each of her other objects $a$ passes on along the edge $b$ in the tree of $a$. If the agent there has left already, go on along the edge of the object that agent has received, until an agent is reached who is still present. So the next owner depends only on the earlier owners of the object and on the objects they have received. The procedure stops when no agent or no object is left. A rule is reallocation-proof if no two agents can jointly misreport and swap their assigned objects to make both weakly better off and at least one strictly better off than under truth, with each agent's assignment unchanged from truth if only that agent submits the proposed misreport.

**Theorem (Papai 2000).** A rule is group strategy-proof, Pareto efficient and reallocation-proof if and only if it is a hierarchical exchange rule.

**Remark.** The inheritance must not depend on other departures. Let $A$ own $x$ and $y$, let $B$ own $z$, and let $y$ pass from $A$ to $C$ if $B$ has left by then, and to $D$ otherwise. Let $A$ rank $x$ first, $B$ rank $z$ first, and $C$ and $D$ rank $y$ first. Then $C$ gets $y$. If $B$ puts $x$ above $z$ instead, $A$ leaves alone, $D$ gets $y$ and $B$ still gets $z$, so $B$ and $D$ can manipulate this rule together.

## Expansion

- Show each hierarchical exchange rule is group strategy-proof, efficient and reallocation-proof by the top-trading-cycles argument applied round by round.
- Conversely, recover the initial ownership from which agent receives each object when all agents rank it first.
- Recover the inheritance structure inductively and show the rule must coincide with the associated hierarchical exchange rule.

## Depends on

- [House allocation and trading-cycles mechanisms](../trading-cycles/house-allocation-and-trading-cycles-mechanisms.md)

## Proof depends on

None.

## Sources

- [Papai, Strategyproof Assignment by Hierarchical Exchange, Econometrica 68 (2000), 1403-1433](https://doi.org/10.1111/1468-0262.00166)
- [Mandal and Roy, Strategyproof Allocation of Indivisible Goods when Preferences are Single-peaked, MPRA Paper 105320 (2020)](https://mpra.ub.uni-muenchen.de/105320/), Section 6.2, Definition 6.1: inheritance trees
