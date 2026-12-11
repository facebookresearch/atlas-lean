# Per m good shifts

For each m ≥ 1, there exist shifts satisfying the approximation property
   AND a minimum element bound `2^m < s * (2 * shiftL m + 2)` for every `s ∈ S`.

For m ≤ 19: S = Icc 1 (2^m), min bound trivially holds since
     2^m ≤ shiftL m, so 2^m / (2·shiftL m) < 1 ≤ min(S).
   For m ≥ 20: probabilistic method. Random S of size shiftL m from
     [1, 2^m] satisfies approx AND the bound `2^m < s * (2·shiftL m + 2)` for all its
     elements with positive probability (using Hoeffding + Von Neumann for approx; Markov for
     the min bound).

The min bound ensures sparsity: an element n in S_m satisfies
   2^m < n·(2·shiftL m + 2). Taking logs,
   m is bounded by log₂ n + O(log log n), so only O(log N) levels
   contribute elements ≤ N.
