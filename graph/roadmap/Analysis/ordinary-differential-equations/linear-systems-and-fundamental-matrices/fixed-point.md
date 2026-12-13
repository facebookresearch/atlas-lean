# Post-pulse value of the periodic solution

`u* = (a / b) (1 - θ) (1 - e^{-bτ}) / (1 - (1 - θ) e^{-bτ})`; for `b > 0`, `τ > 0` and `0 ≤ θ` it
solves the fixed-point equation `u* = (1 - θ) (a / b + (u* - a / b) e^{-bτ})` of the stroboscopic
map (`fixedPoint_eq_stroboscopic`).

## Sources

- S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007 (2007), 64870, Section 2, Lemma 1 and Eq. (18).
