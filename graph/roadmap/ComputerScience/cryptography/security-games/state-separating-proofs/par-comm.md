# Commutativity of SSP parallel composition

For packages `P` with exports `E₁` and `Q` with
exports `E₂`, both with imports `I`, the package `P ∥ Q` is code equivalent to `W ◦ (Q ∥ P)`, where
`W` is the identity package that answers each query of `E₁ + E₂` with the same query of
`E₂ + E₁`.

Brzuska et al. state that $P \mid Q$ and $Q \mid P$ are the same package, their oracles being
named by strings.

## Sources

- C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 8.
