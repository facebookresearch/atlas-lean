# The work-list algorithm computes reaching definitions

On a control-flow graph with
finitely many nodes, run the simple work-list algorithm on the constraint map of reaching
definitions analysis, starting from the empty sets with every node in the work-list, and adding
the successors of a node to the work-list when its value changes. Whatever node each iteration
removes, every run is finite, and every run that cannot continue ends with an empty work-list
and the result of reaching definitions analysis. (Møller and Schwartzbach, *Static Program
Analysis*, Sections 5.3 and 5.8.)
