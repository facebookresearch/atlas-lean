# Instruction count of the FPTAS

With $P' = \sum_i p'_i$, `approx` executes at most
$14 (n + 1)(P' + 1) + 41 n + 9$ word-RAM instructions: $5n$ for loading, $6n$ for $M$, one test,
and, if $M > 0$, two products, at most $7n$ for rounding and the bound of `solveCore_time_le`.
