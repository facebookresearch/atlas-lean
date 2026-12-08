# The algorithm computes the minimum free energy of every window

For `0 < L` and
`i + L ≤ |s|`, the window energy at `i` is the minimum, over all secondary structures on the
window `(s.drop i).take L` with minimum hairpin `m`, of their loop-model free energy under
`shiftEnergy E i` (Zuker's theorem `zukerMFE_eq_inf` on the window).
