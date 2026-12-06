# Frag Dist

The inter-fragment distance `Δ`: the average site score over the SNPs covered
by either fragment, and `0` when neither fragment covers any SNP. (That `Δ` lies in `[0, 1]` is
stated, not proved here, by `fragDist_range_pivot_randomCut`; Mazrouee and Wang, Definition 1.)

## Remarks

Mazrouee and Wang note that normalizing by the number $T_{ik}$ of SNPs covered by either fragment makes the distance range from $0$ to $1$ (Section 2.2, after Eq. (2)). That range is stated by the wanted theorem `fragDist_range_pivot_randomCut`, for fragments that each cover at least one SNP.

## Sources

- S. Mazrouee and W. Wang, "FastHap", Bioinformatics 30(17) (2014), Section 2.2, Definition 1.
