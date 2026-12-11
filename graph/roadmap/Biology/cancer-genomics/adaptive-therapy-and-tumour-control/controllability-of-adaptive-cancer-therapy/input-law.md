# Law of the steps driving the lesion

The law of the i.i.d. steps of the
jump-chain/holding-time construction with event rates `rate p` and successors `afterEvent p`:
each step is a random jump map with independent coordinates, the coordinate at `z` distributed
as `EventJumpHold.jumpPMF (rate p) (afterEvent p) (rate_nonneg p) z`, and an independent
exponential clock of rate `1`.

## Sources

- I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747, Materials and methods, "Model".
