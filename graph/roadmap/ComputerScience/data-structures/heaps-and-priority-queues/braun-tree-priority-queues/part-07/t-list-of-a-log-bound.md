# T List Of A log bound

`O(n log n)` step-count bound for whole extraction by merging on
   `braun` trees: `tListOfA t ≤ 2 * Nat.clog 2 (numNodes t + 1) * numNodes t`
   when `braun t`, via `height_acomplete`. The bound is linearithmic
   in `numNodes t`, not logarithmic: it charges at least one step per
   emitted element.
