# Best-first frontier

The state of the loop is a list of open nodes in insertion order and
an association list of triples `(state, cost, closed)`. In a graph run, the table records each
reached state's least generated cost and whether it is closed; in a tree run it stays empty.
The type itself imposes no consistency or uniqueness conditions.
