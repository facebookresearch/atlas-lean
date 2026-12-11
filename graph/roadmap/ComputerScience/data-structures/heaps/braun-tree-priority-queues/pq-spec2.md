# Pq spec2

The second priority-queue ADT laws, with `delMin` replaced by
   `delMin2`: the empty tree has empty multiset and satisfies `braun`
   and `CartesianTree.HeapOrdered`; insertion adds one occurrence and preserves `braun` /
   `CartesianTree.HeapOrdered`; deletion on a `braun` heap node removes the root occurrence
   and preserves `braun` / `CartesianTree.HeapOrdered`; on a non-empty `braun` heap,
   `SplayTree.root?` is the minimum of the multiset; the root of a heap node
   is `≤` every element; and `isEmpty t = true ↔ msetTree t = 0`.
