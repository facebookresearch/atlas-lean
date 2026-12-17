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

**The source's claims beyond the statement above.** The conjecture is Goemans'. Skutella reports that Goemans conjectured (personal communication, January 2000) that Dinitz, Garg and Goemans's basic result [4] extends to the version with costs (Section 7, p. 21). Morell and Skutella's Conjecture 2 strengthens it: for arbitrary arc costs $c=(c_a)_{a \in A}$ and a (fractional) flow $x$, some unsplittable flow $y$ has $c(y)\le c(x)$ and $x_a - d_{\max} \le y_a \le x_a + d_{\max}$ for all $a \in A$. They describe it as strengthening Goemans' well-known, still open conjecture (their [16], which is Skutella's paper), which leaves out the lower bounds on $y$ (Section 5, p. 491). Their networks are directed acyclic graphs $D=(V,A)$ with a source node $s\in V$ (Section 1.1, p. 478). This folder states the conjecture for any network with one source, acyclic or not, for rational data, nonnegative costs and positive demands, each at a sink other than the source, with a capacity on each arc, under the convention that no demand is larger than any capacity and that $x$ meets the demands within the capacities. [Conjecture refuted](conjecture-refuted.md) states that this folder's form is false.

## Sources

- S. Morell and M. Skutella, *Single source unsplittable flows with arc-wise lower and upper bounds*, Math. Program. 192 (2022), 477–496, Section 1.1, p. 478, and Section 5, Conjecture 2, p. 491, <https://doi.org/10.1007/s10107-021-01704-4>.
- M. Skutella, *Approximating the single source unsplittable min-cost flow problem*, Math. Program. 91 (2002), 493–514, <https://doi.org/10.1007/s101070100260>. The refereed version of the manuscript cited next. Locators and quotations are those of the author's manuscript.
- M. Skutella, *Approximating the single source unsplittable min-cost flow problem*, author's manuscript, Preprint 685 (2000) of the Institut für Mathematik, Technische Universität Berlin, as revised on 25 April 2001, Section 7, p. 21, <https://doi.org/10.14279/depositonce-14730>.
- Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `OWR-2489-003`), CC BY 4.0.
