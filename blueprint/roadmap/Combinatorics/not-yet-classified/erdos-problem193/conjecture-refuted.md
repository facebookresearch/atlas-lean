# Conjecture refuted

Claimed not to hold (unrefereed): Cambie-Kalviainen's preprint constructs a walk in Z^3 with 16 fixed step vectors
(z-steps 1..7, so every vertex is distinct and the range is infinite) and no three collinear
vertices; their public Lean file proves exactly that statement (sorry-free text, not compiled
here). Our encoding (finite S, infinite range, distinct indices and points, collinearity via
vanishing 2x2 minors of q-p, r-p) is matched by that witness, so the target is claimed to be false.
erdosproblems.com and upstream FormalConjectures both record the negative answer. This records
external mathematics; no external Lean proof was replayed or imported by this migration. Source:
S. Cambie, E. Kalviainen, An infinite small-step Z^3-walk with no collinear triple,
arXiv:2609.01766 (2026), https://arxiv.org/abs/2609.01766; erdos193_unconditional (Lean),
https://github.com/ekalvi/erdos-193/blob/fca4e1bd2b423c000a6bef18cf2f3bc0f4bd363e/formal/Hilbert193/Hilbert193/Continuity.lean;
Erdos Problems #193, https://www.erdosproblems.com/193. Moved from
`OpenConjectures/Combinatorics/ErdosProblem193`.
