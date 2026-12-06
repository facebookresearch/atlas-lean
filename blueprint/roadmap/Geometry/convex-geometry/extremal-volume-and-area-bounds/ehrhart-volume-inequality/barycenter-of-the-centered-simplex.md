# Barycenter of the centered simplex

For every natural dimension $n$, the barycenter of $K_n$, the Lebesgue set average $V(K_n)^{-1}\int_{K_n} x\,dx$ of the identity, where $V$ is the real Lebesgue volume with the unit cube of volume one, is zero. This includes the zero-dimensional singleton; the claim does not require $n>0$.

## Depends on

- [The centered dilation of the standard simplex](centered-simplex.md)

## Proof depends on

- [Coordinate formula for the barycenter](set-average-id-apply.md)

## Expansion

Compute the coordinate integrals of the standard simplex from symmetry of its n+1 vertices and use translation and scaling of the barycenter. Treat the zero-dimensional case in the coordinate model.

## Sources

- [OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 8](https://cdn.openai.com/pdf/ten-proofs-oai.pdf)
- [Pinned source: `barycenter_centeredSimplex`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L48-L49)
