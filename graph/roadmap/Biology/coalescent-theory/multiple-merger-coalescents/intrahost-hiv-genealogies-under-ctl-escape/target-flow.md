# The target-cell density between events

A solution
`h(s) = 1 / (1 + c) + (h₀ - 1 / (1 + c)) e^{-g (1 + c) s}`, with `h(0) = h₀` (`targetFlow_zero`), of
`dh/ds = g (1 - h - c h)`, the target-cell equation of the system (2.12) while the total scaled
number `c = ∑_v e_v` of infected cells stays fixed (`hasDerivAt_targetFlow`); its uniqueness is not
proved here.

## Sources

- Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12).
