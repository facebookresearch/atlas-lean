# Well-formed (k, R, C)-DataSAIL instances

An instance $(E, S, f, \epsilon, \delta, B)$
with $n$ elements is well-formed for $k$ folds, $R$ entity types and $C$ classes when every
element has entity type less than $R$, cardinality at least $1$ and classes less than $C$; $S$ has
$n$ rows of $n$ entries each; $f$ has $k$ entries; every encoded rational of $S$, $f$, $\epsilon$,
$\delta$ and $B$ has a positive denominator; and the split fractions and tolerances are
admissible (`ValidParameters`).

## Sources

- R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), 3337, section "The (k, R, C)-DataSAIL problem".
