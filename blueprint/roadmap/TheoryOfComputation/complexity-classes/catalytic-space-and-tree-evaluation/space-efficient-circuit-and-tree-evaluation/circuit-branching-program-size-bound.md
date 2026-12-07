# Williams–Shalunov circuit simulation

There is a universal integer `k ≥ 1` such that
every nonempty well-formed circuit of size `s ≥ n` on `n` inputs over NOT, AND, OR and Boolean
constants, with fan-in at most two, has a single equivalent branching program of size at most
`2 ^ (k * sqrt s * (log s) ^ k)`. Circuit size counts all listed gates, including input and
constant gates; the last gate is the designated output. The logarithm is the natural logarithm.

Program size counts all query entries, with the two fixed Boolean exits represented as labels.
Thus a one-gate input circuit has a program of size one, consistent with `log 1 = 0`; constant
circuits can have size-zero programs. No lower-size cutoff or regularized logarithm is used.
`IsModFree` restricts the gate basis to NOT, AND, OR and Boolean constants. Together with
`IsFanInLeTwo`, this is a standard complete Boolean basis, equivalent up to a constant-factor
change in circuit size to the sources' fan-in-two full binary Boolean basis. Correctness means
agreement with the last gate on every input assignment.

## Sources

- Ryan Williams, "Simulating Time With Square-Root Space", STOC (2025), arXiv:2502.17779, ECCC TR25-017; Yakov Shalunov, "Improved Bounds on the Space Complexity of Circuit Evaluation", CCC (2026), arXiv:2504.20950.
