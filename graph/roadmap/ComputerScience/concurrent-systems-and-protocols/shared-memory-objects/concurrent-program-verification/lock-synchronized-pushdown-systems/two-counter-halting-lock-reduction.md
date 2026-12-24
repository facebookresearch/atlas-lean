# Two-counter halting reduces to pairwise reachability with eight reentrant locks

For a two-counter machine $M$, take the two finite control graphs specified by the simulation from prescribed holdings. Write $q_s$ and $q_f$ for the initial and final machine states and $b$ for the second graph's ready vertex. Keep all vertices and edges of those graphs, and add two distinct locks $h,h'$ not among the six locks $l_i,r_i,t_i$ for $i\in\{1,2\}$.

Prepend a path ending at $q_s$ in the first graph with labels $\operatorname{acq}(h')\,\operatorname{acq}(r_1)\,\operatorname{acq}(r_2)\,\operatorname{acq}(h)\,\operatorname{rel}(h')$. Prepend a path ending at $b$ in the second graph with labels $\operatorname{acq}(h)\,\operatorname{acq}(t_1)\,\operatorname{acq}(t_2)\,\operatorname{rel}(h)\,\operatorname{acq}(h')$. All vertices before the two path endpoints are fresh and mutually distinct, with no outgoing edges except their prescribed path edges. The path starts are the new designated initial vertices, and all lock counts start at zero.

Both prefixes can finish without traversing an edge of either original graph. At such a completion the first thread holds one instance each of $h,r_1,r_2$, the second holds one instance each of $h',t_1,t_2$, and both $l_i$ are free. In the resulting two-thread system, a finite execution from the all-free initial configuration reaches the control pair $(q_f,b)$ if and only if $M$ halts from $(q_s,0,0)$. The final lock counts are unrestricted.

## Depends on

- [Interleaving semantics for finite-state threads with reentrant locks](reentrant-lock-interleaving.md)
- [Two reentrant-lock threads simulate a two-counter machine from prescribed holdings](preloaded-two-counter-simulation.md)

## Proof depends on

None.

## Sources

- Rémi Bonnet, Rohit Chadha, P. Madhusudan, and Mahesh Viswanathan, "Reachability under Contextual Locking", Logical Methods in Computer Science 9(3), Article 21 (2013), doi:10.2168/LMCS-9(3:21)2013, arXiv:1308.2349v3, Section 4.2, proof of Lemma 4.1, pp. 14–15, halting reduction and initialization; Appendix A, p. 17, prefix transitions.
