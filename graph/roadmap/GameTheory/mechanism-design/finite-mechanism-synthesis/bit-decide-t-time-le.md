# Bit-operation cost, explicit form

On a well-formed binary instance with `n` types,
`m + 1` outcomes and every bit list of every entry of length at most `B`, the bit-level decision
procedure takes at most
`n * ((m + 1) * opBound B + m * opBound A) + n * (opBound A + opBound (1 + n * (6 * A + 3)))`
`+ opBound (1 + (n + 1) * (6 * A + 3))` ticks, where `A = 3 * B + 1` and `opBound L` bounds the
cost of one rational operation on operands of length at most `L`. The three summands are upper
bounds for the row phase, the weighted sum and the final comparison, not their exact costs.
