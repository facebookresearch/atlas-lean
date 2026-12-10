# Stroboscopic map of the susceptibles without infection

`F_S(x) = A x (1 - p) e^{AT} / (x (e^{AT} - 1) + A)`; for `A > 0` and `T > 0` it maps `S(nT)` to
`S((n + 1) T)` for every solution `(S, 0)` with `S(nT) > 0` (`IsSolution.succ_eq_strobe`).

## Sources

- J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, Lemma 5 (1).
