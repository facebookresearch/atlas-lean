# Distributed Automata Data

Semantic operations and their defining laws for synchronous distributed automata. `run A G t v`
is the state of vertex `v` at time `t`: every vertex starts in the start state, and at time `t + 1`
it applies the step function to its state, its label and, for each relation `k`, the set of time-`t`
states of its `k`-predecessors. `A` accepts a pointed graph exactly when the distinguished vertex is
in an accepting state at some time `t`, and its language is the set of isomorphism classes of
accepted pointed graphs. A one-relation pointed graph is a directed path when some relabelling of
its vertices makes its edges exactly the consecutive pairs `i → i + 1` and puts the point last. In
the initialized presentation a vertex starts in the state its label selects and then applies one
label-independent transition to its state and the set of states of its predecessors; acceptance is
defined in the same way. `storeLabels` and `uniformInitialization` translate between the two
presentations and preserve acceptance. An initialized automaton is quasi-acyclic when every closed
sequence of possible transitions is constant. `empty A` holds when `A` accepts no pointed graph, and
`directedPathEmpty A` holds when `A` accepts no pointed directed path.
