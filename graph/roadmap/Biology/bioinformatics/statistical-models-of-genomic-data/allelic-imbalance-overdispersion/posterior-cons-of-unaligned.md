# Posterior cons of unaligned

Prepending a pair with no alignment to any candidate leaves every first-pass posterior weight
unchanged (by `readsLikelihood_eq_prod`, `pairLikelihood`, and `phredErrorProb_mem_Ioc`, its Q93
fallback multiplies all candidate likelihoods by the same strictly positive constant). No
positive-evidence assumption is required.

## Sources

- Derived from the unaligned-pair rule of Shukla et al. (2015), Online Methods, “Allele inference”, <https://doi.org/10.1038/nbt.3344>.
