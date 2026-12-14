# T heapify induct

Step-count bound for `heapify`, proved by strong induction on `n`:
   `tHeapify n xs + height (heapify n xs).1 ≤ 5 * n + 1` when
   `n ≤ xs.length`. It is the bound itself, not an induction
   principle; `t_heapify_bound` drops the height term.
