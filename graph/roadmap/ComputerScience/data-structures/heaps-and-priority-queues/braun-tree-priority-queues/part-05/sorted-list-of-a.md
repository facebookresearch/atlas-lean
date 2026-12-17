# Sorted list Of A

Extraction by repeated merging produces a sorted list:
   `List.Pairwise (· ≤ ·) (listOfA t)` when `CartesianTree.HeapOrdered t`, with no `braun`
   hypothesis, by strong induction on `numNodes t`.
