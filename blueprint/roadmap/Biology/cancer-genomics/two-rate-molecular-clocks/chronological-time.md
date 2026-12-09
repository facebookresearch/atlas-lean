# Chronological Time

For any real `T`, set `τ = T * (onset + factor * (diagnosis - onset))`. Then
`chronologicalTime T` is `τ` if `τ ≤ onset` and `onset + (τ - onset) / factor` otherwise.

## Sources

- M. Gerstung, C. Jolly, I. Leshchiner et al., *The evolutionary history of 2,658 cancers*, Nature 578 (2020), 122–128 (https://doi.org/10.1038/s41586-019-1907-7), Supplementary Information, §6.8, for the piecewise rate, and main text, “Reconstructing the life history of tumours”, for molecular time. The closed forms of the burden `M` and of its inverse are derived here.
