# Count bound from min shifts

The count of elements ≤ N in ⋃ shifts m is polylog, using the min bound.

Key argument: if s ∈ shifts m and s ≤ N, then by the min bound
    2^m < s*(2*shiftL m + 2) ≤ N*(2*shiftL m + 2). So
    m < log₂(N*(2*shiftL m + 2)) = log₂ N + log₂(2*shiftL m + 2).
    Since shiftL m = 128m³+1, log₂(2*shiftL m + 2) = O(log m).
    This gives m = O(log N), so only O(log N) levels contribute.
    Each contributes ≤ shiftL m = O(m³) = O((log N)³) elements.
    Total: O((log N)^4).
