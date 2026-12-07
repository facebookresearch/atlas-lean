# Centered bodies attaining the Ehrhart constant

For every integer $n>0$ there exists a [lattice-centered body](is-lattice-centered-body.md) $K\subseteq\mathbb R^n$, that is, a convex compact set with nonempty interior, zero barycenter (the Lebesgue set average of the identity on $K$) and $\operatorname{int}(K)\cap\mathbb Z^n=\{0\}$, whose normalized volume $V(K)$, the real Lebesgue volume with the unit cube of volume one, is $(n+1)^n/n!$.

## Depends on

- [Lattice-centered body](is-lattice-centered-body.md)
- [The centered dilation of the standard simplex](centered-simplex.md)

## Proof depends on

- [Barycenter of the centered simplex](barycenter-of-the-centered-simplex.md)
- [Lattice-normalized volume of the centered simplex](volume-of-the-centered-simplex.md)

## Proof outline

Use the centered simplex. Its strict coordinate inequalities force any interior integer coordinates to be nonnegative, and the strict sum inequality forces their sum to be zero. Check compactness, convexity and nonempty interior separately.

## Sources

- [OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 8](https://cdn.openai.com/pdf/ten-proofs-oai.pdf)
- [Pinned source: `exists_centeredBody_sharp`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L56-L58)
