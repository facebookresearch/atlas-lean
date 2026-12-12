# T heap Of A log bound

`T_heapOfA xs ≤ xs.length * (Nat.clog 2 (xs.length + 1) + 1)`:
   building the insertion heap costs at most one height-plus-one step
   per element, with the height in `Nat.clog 2` form via
   `height_acomplete` and `braun_acomplete`.
