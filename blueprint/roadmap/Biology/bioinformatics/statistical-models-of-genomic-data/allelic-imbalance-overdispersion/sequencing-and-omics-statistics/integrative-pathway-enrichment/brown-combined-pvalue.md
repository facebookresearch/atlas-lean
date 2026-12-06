# Brown Combined PValue

Brown's combined p-value: the survival probability `Pr(χ²_f > x / c)` of the chi-square
law with real `f` degrees of freedom (the gamma law with shape `f / 2` and rate `1 / 2`)
above the scaled observation `x / c`, where `c = brownScale m v` and `f = brownDF m v`
(Brown 1975). Up to the scaling identity
`ProbabilityTheory.gammaMeasure_map_const_mul_eq_gammaMeasureOfMoments`, this is the
survival function of the moment-fitted gamma law `gammaMeasureOfMoments m v` at `x`.
