# The sequential truncation pushout

X⟨n+1⟩ is the pushout $X⟨n⟩∪_{F_{n+1}ΣX_n}F_{n+1}X_{n+1}$, using λ_n and $F_{n+1}σ_n$. The colimit of these truncations is X.

## Proof sketch

Evaluate at each q. The pushout keeps X_q below n+1, inserts exactly $X_{n+1}$ at n+1, and has its free suspended tail above that level. The evaluated structure maps are the original ones, and each fixed level is eventually X_q, proving the colimit identity.

## Depends on

- [A sequential spectrum truncation](sequential-truncation.md)
- [The free stabilization map](../../spectrum-models-and-adjunctions/spectrum-objects-and-adjunctions/diagram-stabilization-map.md)

## Sources

- Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Proc. LMS 82 (2001), 441–512 — [source edition](https://www.math.uchicago.edu/~may/PAPERS/mmssLMSDec30.pdf), Lemma 11.1 and diagram (11.2).
