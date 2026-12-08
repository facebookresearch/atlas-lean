# Lattice-normalized volume of the centered simplex

For each $n>0$, the normalized volume $V(K_n)$ of $K_n$, its real Lebesgue volume with the unit cube of volume one and no extra factor of $n!$, is $(n+1)^n/n!$. Here the standard simplex has volume $1/n!$ before dilation.

## Depends on

- [The centered dilation of the standard simplex](centered-simplex.md)

## Expansion

Compute volume of the standard simplex with the unit-cube convention and apply the affine change-of-variables factor $(n+1)^n$.

## Sources

- [OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 8](https://cdn.openai.com/pdf/ten-proofs-oai.pdf)
- [Pinned source: `normalizedVolume_centeredSimplex`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L52-L53)
