# Associations

The association of variant `m` with trait `t`: the z-score `β / se` divided by `√n`,
where `β` is aligned to the disease-risk allele, `se` is the variant-specific standard error
and `n` is the study's mean sample size for the trait. The domain is `se > 0` and `n > 0`;
where `se = 0` or `n ≤ 0` a denominator is `0` and the value is `0`. Udler et al. (2018),
Materials and methods: the alignment to the risk allele is from "Variant and trait selection",
and the scaling by the square root of the study size from "bNMF clustering".
