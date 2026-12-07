# A fully resistant cell founds a surviving lineage with probability `s`

For parameters
satisfying `Params.IsValid`, the jump chain started from one fully resistant cell in the treatment
phase (`resistantStart 1`) never reaches the empty lesion with probability
`survivalProb b d = 1 - d / b` under `inputLaw p`.

## Sources

- I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747, Results (`s = 1 − d/b` "is the survival probability of the branching process initiated with a single cell").
