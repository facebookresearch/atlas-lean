# Set list Of A

Extraction by repeated merging, at the level of element sets:
   `y ∈ listOfA t ↔ y ∈ t`, for every `t`, proved by strong
   induction on `numNodes t`. Stated as an `Iff` over `List.Mem`
   (the List→Set coercion is not in scope with this file's narrow
   imports).
