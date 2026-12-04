# Corrected Nielsen & Chuang Theorem 5.3 (= Theorem A4.13), as a cardinality bound

`(2 ^ (m - 1) - 1) * φ(N) ≤ 2 ^ (m - 1) * #{good units}`.

Interpreting the uniform choice of a random unit, the probability of drawing a good unit is
`#{good}/φ(N) ≥ 1 - 1/2^{m-1}`. (Nielsen & Chuang print `1 - 1/2^m`; that bound is an erratum.)

## Sources

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 5.3; formalized by Axiomatic AI as `ZMod.orderFinding_good_units_card_ge` in `AxQM/ToMathlib/RingTheory/ZMod/OrderFinding.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167; difficulty band moderate).
