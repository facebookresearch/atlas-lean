# Reachability set and reachability graph

A marking belongs to the reachability set
exactly when the finite-sequence evaluator returns it from the initial marking. The firing
language consists exactly of lists on which that evaluator succeeds. The graph has reachable
markings as vertices, and an edge labelled by a transition exactly when the one-step evaluator
returns its target. Reachability also coincides with the reflexive-transitive closure of the
unlabelled one-step firing relation. The reachability problem is the predicate
`ReachabilityProblem`, asking whether a target marking belongs to the reachability set.
Empty firing sequences are included. The prerequisite provides finite places and transitions
and a nonempty combined vertex type; neither sort separately must be inhabited. Arc weights
and token counts are arbitrary natural numbers, with no capacity or finite-state assumption.

## Sources

- T. Murata, "Petri nets: Properties, analysis and applications", *Proceedings of the IEEE* 77(4):541–580, 1989, §IV-A; J. Esparza and M. Nielsen, "Decidability issues for Petri nets – a survey", BRICS RS-94-8, 1994, §§2–3, https://arxiv.org/abs/2411.01592.
