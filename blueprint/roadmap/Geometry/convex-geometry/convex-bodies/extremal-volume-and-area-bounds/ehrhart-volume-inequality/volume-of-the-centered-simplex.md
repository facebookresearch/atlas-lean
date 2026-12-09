# Lattice-normalized volume of the centered simplex, as a statement

This is the statement that for each $n>0$, the normalized volume $V(K_n)$ of $K_n$, its real Lebesgue volume with the unit cube of volume one and no extra factor of $n!$, is $(n+1)^n/n!$. Here the standard simplex has volume $1/n!$ before dilation. Chapter 8 of OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science* states, in the paragraph after its Theorem 1.1 (p. 220; version of 6 August 2026), that the simplex $(n+1)\Delta_n-(1,\dots,1)$, where $\Delta_n=\operatorname{conv}\{0,e_1,\dots,e_n\}$, has volume $(n+1)^n/n!$, for ordinary Euclidean volume. The source is a preprint; no published version is listed.

## Depends on

- [The centered dilation of the standard simplex](centered-simplex.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 8, "The Sharp Inequality in Ehrhart's Volume Conjecture" (version of 6 August 2026; a preprint): the paragraph after Theorem 1.1, p. 220.
- [Claimed statement: `normalizedVolume_centeredSimplex`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L52-L53)
