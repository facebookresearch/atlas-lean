# Search Work

Mathematical work for a materialized residual matrix and its transpose, followed by BFS from
the sink in the transposed residual graph, as the shortest-path search of Edmonds–Karp does:
one unit per matrix position, processed vertex, and inspected adjacency entry. Matrix reads,
residual tests, and queue operations are atomic; persistent-closure evaluation is excluded.
