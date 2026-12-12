# Sorted list Of B

Extraction by repeated deletion produces a sorted list:
   `List.Pairwise (· ≤ ·) (listOfB' t)` when `braun t` and `CartesianTree.HeapOrdered t`,
   by strong induction on `numNodes t`.
