# Eight-block Fourier operator-norm bound

Let $d\ge 3$ be an integer, and fix any identification of the $2^d$ binary cube positions with $[8]\times[2^{d-3}]$. Write $G$ for the symmetric group of the positions and $H_i$ for the subgroup permuting the fiber at the $i$th first coordinate and fixing every point outside that fiber. Let $\nu:G\to\mathbb R$ be nonnegative with $\sum_{g\in G}\nu(g)=1$ and assume that

$$
\sum_{h\in H_i}\nu(gh)\le \frac{4|H_i|}{|G|}\qquad(i\in[8],\ g\in G).
$$

For every irreducible unitary representation $\rho$ of $G$ on a finite-dimensional complex Hilbert space of dimension $D$,

$$
\left\|\sum_{g\in G}\nu(g)\rho(g)\right\|_{\mathrm{op}}\le \sqrt{32C_1}\,D^{-5/16},
\qquad C_1=\sup_{n\ge 1}\sum_{\lambda\vdash n}D_\lambda^{-1}.
$$

Here $D_\lambda$ is the dimension of the tabloid Specht module, the span of the translates of the column-alternating base row tabloid for $\lambda$ under $S_n$. The Fourier sum is unnormalized and the cap is on each left coset $gH_i$.

## Depends on

- [Complementary permutation coset caps](../complementary-permutation-coset-caps.md)
- [Tabloid Specht modules and all-copy subgroups on occupied boards](../occupied-board-specht-model.md)

## Proof depends on

- [Squared operator-norm bound from complementary coset caps](../operator-norm-bound-from-complementary-coset-caps.md)
- [Complex Specht modules and their character degrees](specht-polytabloid-character-degrees.md)
- [Uniform bound on reciprocal Specht degree sums](uniform-reciprocal-specht-degree-bound.md)

## Expansion

Record the comparison between the two constants using the regular-representation indexing, then the specialization of the squared bound at $b=8$, $B=4$ and $u=1$, including the square-root step.

## Sources

- [Pinned source statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpFirstReciprocal.lean#L205-L226)
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md)
- [Accompanying manuscript: Optimal-order mixing of the Thorp shuffle](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Optimal-order-mixing-of-the-Thorp-shuffle-September-26-2026/paper.pdf), September 26, 2026, Proposition 6.1, equation (6.3) (p. 10). The source is an unrefereed preprint.
- Checked Lean statement: the second conjunct of [`OAI.Thorp.Current.first_reciprocal_main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpShuffle/FirstMain.lean#L13-L33), supplied by [`OAI.Thorp.Current.eight_block_fourier_bound`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpShuffle/FirstFourier.lean#L95-L115). The [comparator and kernel record for `ThorpFirstReciprocal`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json#L15262) certifies the Lean statement only in the binary-position form, not the manuscript's claim for arbitrary positive multiples of eight.
