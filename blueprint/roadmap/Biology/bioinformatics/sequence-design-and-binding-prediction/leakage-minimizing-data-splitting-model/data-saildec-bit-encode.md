# The decision problem on encoded instances

For natural numbers $k$, $R$ and $C$ and an
instance $i$, the (k, R, C)-DataSAIL decision problem accepts the canonical encoding of $i$
exactly when $i$ is well-formed (`DataSAILInstance.WellFormed`) and has a feasible split of
leakage at most its threshold (`DataSAILInstance.Feasible`).

## Sources

- R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eqs. (2)–(6).
