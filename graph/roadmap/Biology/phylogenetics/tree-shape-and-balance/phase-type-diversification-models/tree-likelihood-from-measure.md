# Tree Likelihood From Measure

Branch-length likelihood from a waiting-time law `μ`: an internal stem
contributes the law's density (`measureDensity`) at its length and a pendant
stem the law's tail probability `μ.real (Set.Ioi s)` (censoring: the pendant
waiting time exceeds its observed length). The wanted theorem
`phaseType_branchLength_likelihood` states that, under `IsValidPH` with
`μ = phaseTypeMeasure α Q`, this equals `treeLikelihood` for a tree with positive
branches (`HasPositiveBranches`); this definition does not state it.
