# Maximum credible population allele frequency, recessive model

**Maximum credible population allele frequency, recessive model** (Whiffin et al. 2017,
Materials and Methods and Supplementary Methods): `q_max = A · √(π · G / φ)` for a disorder of
prevalence `π`, a maximum genetic contribution `G` (the largest fraction of the cases attributable
to one gene), a maximum allelic contribution `A` (the largest fraction of a gene's pathogenic
alleles that are one variant) and a penetrance `φ` of the genotypes with two pathogenic alleles.
For `π ≥ 0` and `G ≥ 0` it is the source's `√π · A · √G · (1 / √φ)`
(`maxCredibleAFRecessive_eq`). `Real.sqrt` is `0` on negative numbers, and the value is `0` when
`φ = 0`, as Lean's division is total.
