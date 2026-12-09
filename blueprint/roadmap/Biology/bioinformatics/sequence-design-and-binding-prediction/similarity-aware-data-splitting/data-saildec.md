# The (k, R, C)-DataSAIL problem as a decision problem

For $k$ folds, $R$ entity types and
$C$ classes, it accepts a bitstring $x$ exactly when $x$ decodes, under the canonical bitstring
encoding of instances $(E, S, f, \epsilon, \delta, B)$ (`DataSAILInstance`), to a well-formed
instance with a feasible split of leakage at most $B$; it rejects every bitstring that decodes
to no instance.

## Sources

- R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eqs. (2)–(6).
