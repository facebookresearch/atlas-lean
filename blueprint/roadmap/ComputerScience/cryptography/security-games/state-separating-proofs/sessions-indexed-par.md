# Multi-instance interchange law for SSP parallel composition

For packages `M` with exports
`E₁` and `P` with exports `E₂`, both with imports `I`, and a number `m`, the package
`sessionsIndexed m (M ∥ P)` is code equivalent to
`W ◦ (sessionsIndexed m M ∥ sessionsIndexed m P)`, where `W` is the identity package that answers
the query `(i, a)` of `m` sessions of `E₁ + E₂` with the query `(i, a)` of `m` sessions of `E₁`
or of `E₂`, as `a` is a query of `E₁` or of `E₂`.

Brzuska et al. state $\prod_i (M \mid P)_i \equiv \prod_i M_i \mid \prod_i P_i$, their oracles
being named by strings.

## Sources

- C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 27, third law.
