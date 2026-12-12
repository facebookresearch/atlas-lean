# T List Of B induct

Step-count bound for extraction by repeated deletion, proved by
   strong induction on `numNodes t`: if `braun t` and `height t ≤ n` then
   `tListOfB' t ≤ 3 * (n + 1) * numNodes t`. It is the bound itself, not an
   induction principle; `tListOfB_bound` instantiates it at
   `n = height t`.
