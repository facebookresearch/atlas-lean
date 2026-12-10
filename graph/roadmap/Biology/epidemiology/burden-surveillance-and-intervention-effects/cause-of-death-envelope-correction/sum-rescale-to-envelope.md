# The proportionally corrected draws sum to the envelope

In a stratum with a finite type `ι`
of causes of death, let `d : ι → ℝ` be a posterior draw of the deaths from each cause produced by
cause-specific models, with `∑ c, d c > 0`, and `E` the matching draw of all-cause deaths. Then the
proportionally corrected draws `rescaleToEnvelope d E c = d c * (E / ∑ c', d c')` sum to the
envelope: `∑ c, rescaleToEnvelope d E c = E`.

The correction is that of GBD 2016 Causes of Death Collaborators, The Lancet 390 (2017), 1151–1210,
Methods, “CoDCorrect algorithm for combining estimates”, and appendix 1, section 4.3.2.
