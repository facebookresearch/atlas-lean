# T List Of A induct

Step-count bound for extraction by merging, proved by strong
   induction on `numNodes t`: if `height t ≤ n` then `tListOfA t ≤ 2 * n * numNodes t`,
   for every `t`, with no `braun` / `CartesianTree.HeapOrdered` hypothesis. It is the bound
   itself, not an induction principle; `tListOfA_bound` instantiates it
   at `n = height t`.
