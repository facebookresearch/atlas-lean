# Fiedler-Mochizuki-Kurosawa-Saito theorem: feedback vertex sets of the regulatory graph are determining nodes for all compatible dynamics

For every dissipative dynamics compatible with a regulatory network, a set of nodes determines the long-term behaviour of all nodes exactly when it is a feedback vertex set of the network graph.

Let $\Gamma$ be a finite directed graph on vertices $1,\dots,N$ and consider all systems $x_i'=f_i(x_i,x_{I(i)})$ with $I(i)$ the set of in-neighbours of $i$, each $f_i$ continuously differentiable with $\partial f_i/\partial x_i<0$ everywhere, and satisfying the source's dissipativity conditions, under which the solutions considered are global and bounded. A vertex set $F$ is determining if any two such solutions $x,\tilde x$ with $x_j(t)-\tilde x_j(t)\to0$ as $t\to\infty$ for all $j\in F$ satisfy this for all $j$. $F$ is a feedback vertex set if $\Gamma\setminus F$ has no directed cycle.

**Theorem (Fiedler, Mochizuki, Kurosawa and Saito, 2013).** Under the hypotheses above, $F$ is determining for every such system if and only if $F$ is a feedback vertex set of $\Gamma$:

$$
F\ \text{determining for all compatible}\ f\iff\Gamma\setminus F\ \text{has no directed cycle}.
$$

Sufficiency follows along a topological order of the acyclic remainder: each node's deviation is driven only by deviations of earlier nodes and of $F$, and the self-decay gives a contraction estimate. For necessity, if $F$ misses a directed cycle the source constructs a compatible system with two solutions that agree asymptotically on $F$ but not on the cycle.

## Depends on

- [Feasible instances of FEEDBACK VERTEX SET on digraphs](../../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/feedback-vertex-set/feedback-vertex-set-directed-feasible.md)

## Proof depends on

- [A successful topological sort points every edge forward](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/topological-sorting/success-edge-forward.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Regulatory networks, structurally compatible dynamics, the self-decay condition and dissipativity.
2. Feedback vertex sets and topological orders of acyclic remainders.
3. Determining property via contraction estimates (Gronwall-type) along the topological order.
4. Necessity by constructing two asymptotically distinct solutions when F misses a cycle.

## Sources

- [B. Fiedler, A. Mochizuki, G. Kurosawa and D. Saito, *Dynamics and control at feedback vertex sets. I: Informative and determining nodes in regulatory networks*, Journal of Dynamics and Differential Equations 25(3) (2013), 563-604.](https://doi.org/10.1007/s10884-013-9312-7)
