# T sort B

Step-count bound for Algorithm B: `T_heapOfB xs + tListOfB' (heapOfB xs) ≤ 3 * xs.length *
   (Nat.clog 2 (xs.length + 1) + 3) + 1`.
