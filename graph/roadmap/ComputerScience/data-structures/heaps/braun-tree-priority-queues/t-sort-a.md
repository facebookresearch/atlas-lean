# T sort A

Step-count bound for Algorithm A: `T_heapOfA xs + tListOfA (heapOfA xs) ≤ 3 * xs.length *
   (Nat.clog 2 (xs.length + 1) + 1)`.
