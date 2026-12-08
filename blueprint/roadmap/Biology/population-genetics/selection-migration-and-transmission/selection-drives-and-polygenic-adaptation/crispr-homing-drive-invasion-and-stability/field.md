# Vector field of the homing-drive model

The genotype frequencies `x : Sym2 α → ℝ` of the
model of Noble et al. (2017, Materials and Methods) evolve by `x' = field f p x`, where
`field f p x g = Z_g - ψ ^ 2 * x g`. Here `F = gameteRate f p x` gives the gamete production
rates, `ψ = ∑ c, F c` is the total gamete production rate, so that `ψ ^ 2` is a density-dependent
death rate, and `Z_g` is the sum of `F a * F b` over the ordered pairs `(a, b)` of alleles with
`s(a, b) = g`, the rate at which random union of gametes forms zygotes of genotype `g`.
