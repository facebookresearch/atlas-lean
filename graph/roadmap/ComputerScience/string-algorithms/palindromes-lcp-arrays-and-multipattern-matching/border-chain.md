# KMP border chain

For a positive prefix length `n` within the table, emit the failure
value at index `n - 1` and continue from that smaller length. Stop at prefix length zero or
outside the table, emitting no further entries. Thus zero is the final entry of every chain
started at a valid positive length, not an entry of the chain started at zero.
