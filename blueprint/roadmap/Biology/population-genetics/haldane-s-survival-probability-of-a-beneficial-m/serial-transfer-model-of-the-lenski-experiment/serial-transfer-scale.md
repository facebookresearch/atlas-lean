# Serial Transfer Scale

The coalescent time-scale constant `2 * (1 - 1 / γ)` of the serial-transfer model: the
denominator of the rescaled observation generations `⌊N * t / (2 * (1 - 1 / γ))⌋`. Positive
for `γ > 1`. In González Casanova, Kurt, Wakolbinger and Yuan 2016 (proof of Theorem 2.5,
arXiv:1505.01751 numbering) `N * c_{γ,N} → 2 * (1 - 1 / γ)`; this is the
third conclusion of `tendsto_serialTransfer_kingman`, not proved here.
