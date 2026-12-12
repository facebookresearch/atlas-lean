# Likelihood Share Weight

The weight of a read pair in the second pass for candidate `a` after the first allele `w`:
the share `l_a / (l_a + l_w)` of the candidate's pair likelihood `l_a` when the pair aligns to
both `a` and `w`, and `1` otherwise. Main's `secondWeight` instead uses shares of centered
sequence log gains, as in the POLYSOLVER v1.0 script.

## Sources

- Shukla et al. (2015), Online Methods, “Allele inference”, <https://doi.org/10.1038/nbt.3344>.
