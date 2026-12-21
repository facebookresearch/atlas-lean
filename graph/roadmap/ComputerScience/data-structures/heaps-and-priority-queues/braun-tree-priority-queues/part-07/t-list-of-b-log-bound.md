# T List Of B log bound

`O(n log n)` step-count bound for whole extraction by repeated
   deletion on `braun` trees: `tListOfB' t ≤ 3 * (Nat.clog 2 (numNodes t + 1) + 1) * numNodes t`
   when `braun t`, via `height_acomplete`. The bound is linearithmic
   in `numNodes t`, not logarithmic: it charges at least one step per
   emitted element.
