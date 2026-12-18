# Interchange law for SSP packages

For packages `P` with exports `E₁` and imports `I₁`, `R`
with exports `E₂` and imports `I₂`, `Q` with exports `I₁` and imports `J`, and `S` with exports `I₂`
and imports `J`, the package `(P ◦ Q) ∥ (R ◦ S)` is code equivalent to `P.parSum R ◦ (Q ∥ S)`, where
`P.parSum R` is the parallel composition of `P` and `R` that imports `I₁ + I₂`, `P` calling the
oracles of `I₁` and `R` those of `I₂`.

Brzuska et al. state the law for packages $M_0, M_1, M_0', M_1'$ with disjoint output interfaces
$\mathrm{out}(M_0)$, $\mathrm{out}(M_1)$ and $\mathrm{out}(M_0')$, $\mathrm{out}(M_1')$ under the
conditions $\mathrm{out}(M_0) \subseteq \mathrm{in}(M_0')$ and
$\mathrm{out}(M_1) \subseteq \mathrm{in}(M_1')$, a misprint for
$\mathrm{in}(M_0) \subseteq \mathrm{out}(M_0')$ and $\mathrm{in}(M_1) \subseteq \mathrm{out}(M_1')$,
which the compositions $M_0 \circ M_0'$ and $M_1 \circ M_1'$ need and which hold here.

## Sources

- C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 9.
