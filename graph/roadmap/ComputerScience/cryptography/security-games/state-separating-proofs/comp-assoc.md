# Associativity of SSP sequential composition

For packages `P` with exports `E` and imports
`I`, `Q` with exports `I` and imports `J`, and `R` with exports `J` and imports `K`,
$(P \circ Q) \circ R$ and $P \circ (Q \circ R)$ are code equivalent, through the bijection
$((s, t), r) \mapsto (s, (t, r))$ of their states.

## Sources

- C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 6.
