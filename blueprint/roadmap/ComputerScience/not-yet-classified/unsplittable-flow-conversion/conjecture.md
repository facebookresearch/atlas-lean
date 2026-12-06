# Conjecture

Goemans' *cost-preserving single-source unsplittable-flow conjecture*, in this folder's form,
asserts that for every network with one source, finitely many vertices and arcs, and rational
data, namely a capacity and a nonnegative cost on each arc and positive demands, each at a sink
other than the source and none larger than any capacity, every splittable flow $x$ that meets the
demands within the capacities has an unsplittable flow $y$ with $y_e \le x_e + d_{\max}$ on every
arc $e$ and $\sum_e c_e y_e \le \sum_e c_e x_e$. Here a splittable flow is nonnegative on every arc
and conserves flow, the source sending out the total demand and each sink taking in the demands
at it; an unsplittable flow routes each demand along a single simple path from the source to its
sink, its value on an arc being the sum of the demands routed through that arc; $c_e$ is the cost
of the arc $e$; and $d_{\max}$ is the largest demand.

## Remarks

The conjecture is Goemans'. Skutella reports it: "Goemans (personal communication, January 2000) conjectures that the basic result of Dinitz, Garg, and Goemans [4] discussed above can be generalized to the problem with costs" (Section 7, p. 21). Morell and Skutella state a strengthening, "Given arbitrary cost $c=(c_a)_{a \in A}$ on the arcs and a (fractional) flow $x$, there exists an unsplittable flow $y$ such that $c(y)\le c(x)$ and $x_a - d_{\max} \le y_a \le x_a + d_{\max}$ for all $a \in A$" (Conjecture 2), of which they write: "This conjecture is a strengthening of a famous, yet still unresolved conjecture of Goemans (see [16]) which does not take the lower bounds on $y$ into account" (Section 5, p. 491); their [16] is Skutella's paper. In Morell and Skutella's description, whose networks are directed acyclic graphs ("Let $D=(V,A)$ be a directed acyclic graph with source node $s\in V$", Section 1.1, p. 478), Goemans' conjecture is their Conjecture 2 without the lower bounds $x_a - d_{\max} \le y_a$: for arbitrary costs on the arcs of such a network, every splittable flow $x$ that meets the demands has an unsplittable flow $y$ with $c(y) \le c(x)$ and $y_a \le x_a + d_{\max}$ on every arc. This folder states it for any network with one source, acyclic or not, for rational data, nonnegative costs and positive demands, each at a sink other than the source, with a capacity on each arc, under the convention that no demand is larger than any capacity and that $x$ meets the demands within the capacities. [Conjecture refuted](conjecture-refuted.md) states that this folder's form is false.

## Sources

- M. Skutella, *Approximating the single source unsplittable min-cost flow problem*, Math. Program. 91 (2002), 493–514, <https://doi.org/10.1007/s101070100260>. The refereed version of the manuscript cited next. Locators and quotations are those of the author's accepted manuscript.
- M. Skutella, *Approximating the single source unsplittable min-cost flow problem*, author's accepted manuscript, Section 7, p. 21, <https://doi.org/10.14279/depositonce-14730>.
- S. Morell and M. Skutella, *Single source unsplittable flows with arc-wise lower and upper bounds*, Math. Program. 192 (2022), 477–496, Section 1.1, p. 478, and Section 5, Conjecture 2, p. 491, <https://doi.org/10.1007/s10107-021-01704-4>.
