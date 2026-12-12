# Heapify correct

Correctness of the `heapify` construction: if `heapify n xs = (t, ys)`
   and `n ≤ xs.length`, then `numNodes t = n`, `CartesianTree.HeapOrdered t`, `braun t`, and
   `msetTree t` is the multiset of `xs.take n`. Proved by strong
   induction on `n`.
