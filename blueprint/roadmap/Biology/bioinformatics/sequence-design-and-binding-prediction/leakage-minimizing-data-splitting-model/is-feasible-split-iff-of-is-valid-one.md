# Data with one class have the same feasible splits for more classes

**Data with one class have the same feasible splits for more classes** (Step 1 of the proof
of Theorem 1). Let $d$ be a dataset whose elements have entity types less than $R$, cardinalities
at least $1$ and no class other than $0$ (`IsValid R 1`), and let $C \ge 1$. Then for all split
fractions $s$, tolerances $\epsilon$ and $\delta$ and every split $\pi$ into $k$ folds, $\pi$
is feasible for $R$ entity types and $C$ classes if and only if it is feasible for $R$ entity
types and one class: the stratification constraints of the classes $c \ge 1$ hold for every
split.

## Sources

- R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), 3337, Methods, section "Proof of Theorem 1", Step 1.
