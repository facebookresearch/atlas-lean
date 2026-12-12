# Serial cost, explicit form

For every instance and declared dimensions `n`, `m`, with
structural size `S = inputBits` and `L = 1 + (n + 1)(6(S + 1) + 3)` bounding the length of the
accumulator, the serial procedure takes at most `C + R + W + A + S + opBound L + 1` ticks, where
`C = (n + 1)((m + 1) entryBound S + (m + 1)) + (n + 1)` bounds the promise check,
`R = (n + 1)(S + 2 + m (2(S + 1) + opBound (S + 1)) + S + 1)` the row scans,
`W = (n + 1)(S + 1)` the weight reads, and `A = (n + 1)(opBound (S + 1) + opBound L)` the
multiplications and additions of the accumulator; `S + opBound L + 1` pays for copying the
threshold, the final comparison and the answer. No shape hypothesis is needed.
