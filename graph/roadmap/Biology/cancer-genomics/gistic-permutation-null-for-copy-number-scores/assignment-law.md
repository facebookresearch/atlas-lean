# Assignment Law

The law after a finite list of temperatures in chronological order (Zack et al. 2013,
Online Methods §7). Start uniformly within `(lineage, sublineage)` for each chromosome. At each
step draw a uniform chromosome and an independent uniform ordered pair of distinct samples
within one lineage and apply `swapStep`. Pooling eligible pairs fixes the lineage weights. If
there is no chromosome or no eligible pair, leave the current assignment unchanged.
