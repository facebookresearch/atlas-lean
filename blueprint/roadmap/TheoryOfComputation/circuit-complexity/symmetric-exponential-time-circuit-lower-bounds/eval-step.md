# Eval Step

A fixed interpreter for all circuits, seeds and vertex addresses. Circuit gate records
(`program.lines`), output-wire records and the seed are read-only random-access arrays.
Each transition performs a bounded number of word operations: a gate has at most two
arguments, and a load or copy handles one bit. Memory updates are single-cell writes.
Words hold indices of `O(log (n + C.size + T))` bits on valid instances; the depth and vertex
index are supplied in binary. This is an operational word-RAM model, not a claim about the
cost of reducing Lean functions or of simulating RAM on a Turing machine.
