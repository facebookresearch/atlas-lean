# Extinction probability of a fully resistant lineage

For parameters satisfying
`Params.IsValid` and every `m`, the jump chain started from `m` fully resistant cells in the
treatment phase (`resistantStart m`) reaches the empty lesion with probability `(d / b) ^ m`
under `inputLaw p`.

## Sources

- I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747, Results (`s = 1 − d/b` "is the survival probability of the branching process initiated with a single cell"; fully resistant cells keep the rates `b, d`, Materials and methods, "Model").
