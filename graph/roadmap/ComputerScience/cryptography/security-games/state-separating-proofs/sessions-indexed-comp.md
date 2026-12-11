# Multi-instance interchange law for SSP sequential composition

For a package `M` with
exports `E` and imports `I`, a package `N` with exports `I` and imports `J`, and a number `m`,
$\prod_{i} (M \circ N)_i$ is code equivalent to $\prod_{i} M_i \circ \prod_{i} N_i$:
`sessionsIndexed m (M ◦ N) ≡ᶜ sessionsIndexed m M ◦ sessionsIndexed m N`.

## Sources

- C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 27, first law.
