# Weighted Law

`weightedLaw w = ∑ a, ENNReal.ofReal (w a / ∑ b, w b) • Measure.dirac a`: the point mass at
each `a`, weighted by `w a` divided by the total weight `∑ b, w b`, a negative quotient counting as
zero. A zero total weight gives the zero measure.
