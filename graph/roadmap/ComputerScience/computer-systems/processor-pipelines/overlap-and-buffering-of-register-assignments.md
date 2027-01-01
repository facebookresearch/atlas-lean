# Overlap and buffering of register assignments

For an unbuffered straight-line segment, which reads and writes may overlap while preserving the history of each register? The history records its initial value and then each value written to it. The comparison is with serial execution, not just the final states in [Non-conflicting register assignments commute](non-conflicting-register-assignments-commute.md).

For buffered execution, compare instead the value supplied to each operand and the final contents of each register. How should a result reach a waiting operand if a later instruction has taken over its destination?

## Depends on

- [Register assignments as state updates](register-assignments-as-state-updates.md)
- [Register conflicts and data hazards](register-conflicts-and-data-hazards.md)

## Proof depends on

None.

## Expansion

- Specify the allowed interleavings of operand reads and result writes and compare each register's history with serial execution for a non-conflicting pair.
- Extend the comparison to a segment in which every pair of distinct positions passes the conflict test, including positions with identical instructions.
- For an unbuffered schedule, account for order forced by chains of conflicts through intervening instructions.
- Determine when copying an earlier instruction's operands to private storage before starting a later writer removes the write-after-read constraint.
- Specify forwarding to waiting operands and replacement of a destination's producer tag so that an older result cannot overwrite a newer one.
- Check that each consumer still receives its last preceding writer's value when both kinds of buffering are used.

## Sources

- R. M. Keller, [*Look-ahead processors*](https://doi.org/10.1145/356654.356657), *ACM Computing Surveys* 7(4), 1975, pp. 180–181 (concurrent execution and precedence), pp. 183–184 (operand and result buffering), pp. 185–186 and Fig. 10 (forwarding and tag replacement) (not read; unverified).
- A. Bestavros, *Parallel Computing: Models, Languages, and Architectures*, Boston University, CS-551, 20 September 1994, Lecture 03, Software Parallelism (pairwise conditions for a family of processes) (not read; unverified).
