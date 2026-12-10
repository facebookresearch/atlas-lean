# Barycenter of the centered simplex, as a statement

This is the statement that for every natural dimension $n$, the barycenter of $K_n$, the Lebesgue set average $V(K_n)^{-1}\int_{K_n} x\,dx$ of the identity, where $V$ is the real Lebesgue volume with the unit cube of volume one, is zero. This includes the zero-dimensional singleton; the claim does not require $n>0$. Chapter 8 of OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science* states, in the paragraph after its Theorem 1.1 (p. 220; version of 6 August 2026), that the simplex $(n+1)\Delta_n-(1,\dots,1)$, where $\Delta_n=\operatorname{conv}\{0,e_1,\dots,e_n\}$, has barycenter $0$. The statement for every natural $n$, including $n=0$, is that of `barycenter_centeredSimplex`, a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`). The source is a preprint; no published version is listed.

## Depends on

- [The centered dilation of the standard simplex](centered-simplex.md)

## Proof depends on

- [Coordinate formula for the barycenter](set-average-id-apply.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 8, "The Sharp Inequality in Ehrhart's Volume Conjecture" (version of 6 August 2026; a preprint): the paragraph after Theorem 1.1, p. 220.
- [Claimed statement: `barycenter_centeredSimplex`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L48-L49)
