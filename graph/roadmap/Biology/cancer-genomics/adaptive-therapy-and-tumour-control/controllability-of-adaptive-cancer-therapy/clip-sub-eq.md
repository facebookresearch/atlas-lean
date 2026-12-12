# Projected gradient step, one time

**Projected gradient step, one time** (Scagliotti et al., Proposition 2.8). For a dose value
`d ∈ [0, D_max]`, a gradient value `g ∈ ℝ` and a step `η > 0`, clipping `d - η g` to
`[0, D_max]` gives the same value as clipping `d + η v`, where `v = tangentProj D_max d (-g)` is
the tangent-cone projection formula (2.27) applied to `-g`.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Proposition 2.8 and equations (2.26)–(2.27).
