# Williams–Shalunov circuit simulation

There is a universal integer `k ≥ 1` such that
every nonempty well-formed circuit of size `s ≥ n` on `n` inputs over NOT, AND, OR and Boolean
constants, with fan-in at most two, has a single equivalent branching program of size at most
`2 ^ (k * sqrt s * (log s) ^ k)`. Circuit size counts all listed gates, including input and
constant gates; the last gate is the designated output. The logarithm is the natural logarithm.

Program size counts all query entries, with the two fixed Boolean exits represented as labels.
No lower-size cutoff or regularized logarithm is used. `IsModFree` restricts the gate basis to
NOT, AND, OR and Boolean constants. Correctness means agreement with the last gate on every input
assignment.

## Sources

- Ryan Williams, "Simulating Time With Square-Root Space", STOC (2025), arXiv:2502.17779, ECCC TR25-017; Yakov Shalunov, "Improved Bounds on the Space Complexity of Circuit Evaluation", CCC (2026), arXiv:2504.20950.
