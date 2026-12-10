# Resistant potential cells

The founder `(i, [])` is sensitive. The daughter `(i, x :: p)`
is resistant when its mother `(i, p)` is resistant, or when `x = true` and
`Mutates u ξ (i, p)`: at a mutating division of a sensitive mother the daughter
`(i, true :: p)` is resistant and the daughter `(i, false :: p)` is sensitive.

## Sources

- L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540, <https://doi.org/10.1038/nature11219> (PMC3436069), Supplementary Appendix §§1.1 and 2 (birth–death model with rates `b`, `d` and resistance mutations per cell division); Y. Iwasa, M. A. Nowak, F. Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566, <https://doi.org/10.1534/genetics.105.049791>, abstract (sensitive cells mutate into resistant ones).
