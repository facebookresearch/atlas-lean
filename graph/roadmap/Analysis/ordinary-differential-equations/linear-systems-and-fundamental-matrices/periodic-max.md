# Value of the periodic solution at the pulse times

`(a / b) (1 - e^{-bτ}) / (1 - (1 - θ) e^{-bτ})`. For `b > 0`, `τ > 0` and `0 ≤ θ`, it is the value
of the periodic solution at the pulse times (`periodicSolution_mul_period`) and, for `a ≥ 0`, its
largest value (`periodicSolution_le_periodicMax`).

## Sources

- S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007 (2007), 64870, Section 2, Lemma 1 (the value of Eq. (16) at `t = (k + 1) τ`).
