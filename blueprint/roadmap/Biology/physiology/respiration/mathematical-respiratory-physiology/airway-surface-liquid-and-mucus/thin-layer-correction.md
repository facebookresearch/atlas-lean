# Thin Layer Correction

Per-generation thin-layer correction: `thinLayerCorrection RE RA dmu` is
`2 * dmu * (RE - RA) + dmu ^ 2`, the exact gap between the thin-layer annular
factor `2 * RE * dmu` and the true annular area `RA ^ 2 - Rmu ^ 2` when
`dmu = RA - Rmu`. It is second order in the mucus thickness `dmu` and the
periciliary thickness `RE - RA`.
