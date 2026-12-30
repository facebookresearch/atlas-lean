# Network model and feasible rate allocations

Consider a network with $S$ sources and $L$ links, where $S$ and $L$ are nonnegative integers. Link $l$ has real capacity $c_l > 0$. The nonnegative real coefficient $A_{l,s}$ measures how much traffic source $s$ sends over link $l$ per unit of its rate. The coefficients need not sum to one or be bounded by one: traffic may be duplicated.

A *rate allocation* is a vector $x \in \mathbb R^S$. The *feasible set* consists of the allocations satisfying

$$
x_s \ge 0 \quad (1 \le s \le S), \qquad
\sum_{s=1}^S A_{l,s} x_s \le c_l \quad (1 \le l \le L).
$$

This is the feasible region of the linear program with constraint matrix $A$, right-hand side $c$ and zero objective. With no links there are no capacity constraints. With no sources the unique rate vector is empty and each link load is zero.

## Remarks

Other pages state the related criteria and results:

- [Route membership criterion](../mem-route-iff.md) identifies the links a source uses.
- [Binary routing criterion](../is-binary-iff.md) describes the case without load sharing.
- [Saturation criterion](../saturated-iff.md) describes when a link is full.
- [Geometry of the feasible rate allocations](../feasible-geometry.md) covers the polyhedron, the bounded polytope case, sources with empty routes and positive allocations.

## Sources

- J.-Y. Le Boudec, *Rate adaptation, congestion control and fairness: a tutorial*, EPFL, version of 1 November 2021, <https://leboudec.github.io/leboudec/latex/cc/LEB3132.pdf>, §1.2.1, p. 10, for routing and feasibility. Strictly positive capacities, the allowance for empty index sets and the zero objective are conventions of this formulation.
