# Total heaps, permission masks and restriction

Locations are pairs of an object identifier and a field identifier. A total heap $H$ assigns a value to every location. A mask $\Pi$ assigns each location a rational in $[0,1]$: zero means no permission. Compatible masks have pointwise sum at most one; their combination is that sum. Two heaps agree on a mask if their values agree at every location where the mask is positive.

The partial fractional heap $H|_\Pi$ has domain exactly the positive support of $\Pi$. Its entry at a supported location $l$ is the pair $(H(l),\Pi(l))$. Thus agreement on the support gives identical restrictions for a fixed mask, even if the total heaps differ elsewhere.

## Depends on

- [Fractional permission shares](../permission-accounting/fractional-and-counting-permission-models.md)

## Proof depends on

Definition only; equality of restrictions is extensional.

## Sources

- Matthew J. Parkinson and Alexander J. Summers, [*The Relationship Between Separation Logic and Implicit Dynamic Frames*](https://pm.inf.ethz.ch/publications/ParkinsonSummers11.pdf), ECOOP 2011, Definitions 6–8 (total heaps, mask combination, agreement and restriction).
