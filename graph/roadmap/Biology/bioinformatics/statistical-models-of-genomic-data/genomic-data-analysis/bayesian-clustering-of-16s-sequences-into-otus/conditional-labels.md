# Conditional Labels

Each labeling has mass given by applying `ENNReal.ofReal` to the ratio of the complete-data
likelihood to the mixture likelihood. This defines a conditional probability law if
`Valid L U s` holds for some `L, U` with `0 < L`. A zero denominator gives the zero measure.
