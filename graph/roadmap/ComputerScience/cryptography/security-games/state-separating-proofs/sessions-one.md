# A single SSP session is a renamed package

For a package `P` with exports `E`, the package
`sessions 1 P`, whose oracles are those of `P` with the index `0`, is code equivalent to `W ◦ P`,
where `W` is the identity package that answers the query `(0, a)` with the query `a`.

Brzuska et al. state $M_{i-} \equiv \mathrm{ID}_{\mathrm{out}(M), i-} \circ M$ for every index
$i$; here the index is $0$, the only one of a single session.

## Sources

- C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 27, fourth law.
