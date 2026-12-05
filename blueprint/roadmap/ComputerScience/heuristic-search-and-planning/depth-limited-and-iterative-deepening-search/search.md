# Search

Iterative deepening from the initial state. Run DFS with limits `0, 1, …, cap`, stopping
at the first successful pass. Return its solution (or `none` on bounded exhaustion) and the
cumulative number of generated nodes, counting each pass's root separately.
