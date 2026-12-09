# Associativity of SSP parallel composition

For packages `P`, `Q` and `R` with exports `E₁`,
`E₂` and `E₃`, all with imports `I`, the package `(P ∥ Q) ∥ R` is code equivalent to
`W ◦ (P ∥ (Q ∥ R))`, where `W` is the identity package that answers each query of
`(E₁ + E₂) + E₃` with the same query of `E₁ + (E₂ + E₃)`.

Brzuska et al. state that $(P \mid Q) \mid R$ and $P \mid (Q \mid R)$ are the same package, their
oracles being named by strings.

## Sources

- C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 8.
