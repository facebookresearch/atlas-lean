# Reconstructed Likelihood

`reconstructedLikelihood b d t T = (numLeaves - 1)! * treeDensity b d t T`: the
source's likelihood convention of Eq. (19), multiplying the planar first-event density by
`(number of tips - 1)!`. This fixes the reference-density normalization; it does not
condition on a fixed tip count or on survival. The stem is included.
