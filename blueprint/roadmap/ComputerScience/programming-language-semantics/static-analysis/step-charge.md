# Charge for one work-list iteration

On a `Step f dep`, charge one unit each for the
nonempty test and removal, and `k` for evaluating and comparing the constraint and, on a
change, assigning its value. On a change at node `i`, also charge `1 + (dep i).card` to retrieve
and enumerate its dependencies, and one unit for each attempted addition, even for a node already
present. This does not charge initialization, the final empty test or building `dep`.
