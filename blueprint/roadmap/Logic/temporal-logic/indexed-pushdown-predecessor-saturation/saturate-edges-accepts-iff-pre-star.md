# Saturate Edges accepts iff pre Star

The indexed edge algorithm, with the input final states retained, recognizes exactly the
reflexive-transitive predecessors of the target configurations. The list `base` enumerates exactly
`A.edges`, with duplicates allowed. Every rule must push at most two symbols, and the original
automaton must have no edge into a control location.
