# Introns of a component of the junction-sharing graph

Let $s$ be a finite set of introns, given as pairs of sites whose equality is decidable, and let $C$ be a connected component of its [junction-sharing graph](junction-sharing-graph.md). The *introns of $C$* are the introns of $s$ that a breadth-first search from an intron of $C$ reaches. This finite set does not depend on the intron from which the search starts, and it [consists of exactly the vertices of $C$](../mem-component-introns-iff.md).
