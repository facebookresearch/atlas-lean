# Safety by inductive invariants

Let $S$ be a set of states with a labelled transition relation $\to$, let $I \subseteq S$ be a set of initial states and $B \subseteq S$ a set of bad states. A set $J \subseteq S$ is *inductive* if $I \subseteq J$ and $J$ is closed under every transition, whatever its label. Every inductive set is an *invariant*: it contains every state reachable from $I$ by a finite execution, including the empty one. The set of reachable states is the least inductive set. And no bad state is reachable if and only if there is an inductive set disjoint from $B$.

## Sources

- A. R. Bradley, "SAT-based model checking without unrolling", *VMCAI 2011*, LNCS 6538, Springer, 2011
