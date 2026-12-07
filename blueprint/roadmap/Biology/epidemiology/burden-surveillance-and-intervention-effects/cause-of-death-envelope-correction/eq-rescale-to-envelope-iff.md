# The proportionally corrected draw is the unique proportional vector with the envelope's total

**The proportionally corrected draw is the unique proportional vector with the envelope's
total.** In a stratum with a finite type `ι` of causes of death, let `d : ι → ℝ` be a posterior
draw of the deaths from each cause produced by cause-specific models, with `∑ c, d c > 0`, and `E`
the matching draw of all-cause deaths. A vector `v : ι → ℝ` is the proportionally corrected draw,
`v c = rescaleToEnvelope d E c = d c * (E / ∑ c', d c')` for every cause `c`, if and only if `v` is
proportional to `d`, `v c = k * d c` for every cause `c` for some real `k`, and sums to the
envelope, `∑ c, v c = E`. So the corrected draw is the unique vector proportional to `d` that sums
to `E`.

The correction is that of GBD 2016 Causes of Death Collaborators, The Lancet 390 (2017), 1151–1210,
Methods, “CoDCorrect algorithm for combining estimates”, and appendix 1, section 4.3.2.
