# Proportional rescaling to the envelope preserves cause fractions

In a stratum with a
finite type `ι` of causes of death, let `d : ι → ℝ` be a posterior draw of the deaths from each
cause produced by cause-specific models, with `∑ c, d c > 0`, and `E` the matching draw of
all-cause deaths, with proportionally corrected draws
`rescaleToEnvelope d E c = d c * (E / ∑ c', d c')`. Then:

* if `E > 0`, the corrected cause fractions are the uncorrected ones:
  `rescaleToEnvelope d E c / E = d c / ∑ c', d c'` for every cause `c`;
* if `E = 0`, every corrected draw is `0`;
* if `E > 0`, the ratios between causes are preserved:
  `rescaleToEnvelope d E c / rescaleToEnvelope d E c' = d c / d c'` for all causes `c` and `c'`;
  when `d c' = 0`, both sides are `0`, with `x / 0 = 0`.

The correction is that of GBD 2016 Causes of Death Collaborators, The Lancet 390 (2017), 1151–1210,
Methods, “CoDCorrect algorithm for combining estimates”, and appendix 1, section 4.3.2.
