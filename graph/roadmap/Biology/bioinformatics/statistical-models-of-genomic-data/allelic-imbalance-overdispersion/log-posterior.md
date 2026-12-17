# Log posterior

If candidate `a` has positive prior `fₐ`, each observed pair has positive likelihood under
`a`, and joint evidence `Z = ∑ᵦ fᵦ ∏ₖ P(rₖ ∣ b)` is positive, then `log P(a ∣ reads) = log fₐ
+ ∑ₖ log P(rₖ ∣ a) − log Z`. All logarithms are natural.

## Sources

- Log score of Shukla et al. (2015), Online Methods, “Allele inference”, <https://doi.org/10.1038/nbt.3344>.
