# Fixed-sweep total-variation mixing on binary slots

Let $G_d$ be the symmetric group on the binary $d$-cube slots, $\mu_d$ the law of one coordinate sweep in increasing coordinate order, and $U_d$ the uniform law on $G_d$. For $w\ge 1$, let $\mu_d^{*w}$ denote the law of the composition of $w$ independent sweeps, with earliest acting first. For a deterministic initial permutation $\tau$, the final law has mass $\mu_d^{*w}(g\tau^{-1})$ at $g\in G_d$.

There is one positive integer $w$ such that, for each $\varepsilon>0$, for all sufficiently large $d$ and every $\tau\in G_d$,

$$
\frac12\sum_{g\in G_d}\left|\mu_d^{*w}(g\tau^{-1})-U_d(g)\right|\le\varepsilon.
$$

The count $w$ is in sweeps, not individual pair-swap-and-rotate steps. The law here is a full permutation law, not its projection onto a marked list.

## Depends on

- [Coordinate-fiber sweeps on the binary cube](binary-sweep-step-law.md)
- [Convolution powers on a finite group](../../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/conv-pow.md)
- [Total variation distance of functions on a finite set](../../mixing-times-of-markov-chains/tv-dist.md)

## Proof depends on

- [Operator-norm contraction for a binary coordinate sweep](binary-sweep-operator-power-contraction.md)
- [The sign of a binary coordinate sweep has mean zero](binary-sweep-expected-sign-zero.md)
- [Restricted reciprocal Specht degree sum](reciprocal-degrees-and-eight-block-fourier.md), using the vanishing sum that excludes the one-row and one-column representations.
- [Fourier transform of a convolution power](../../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/fourier-conv-pow.md)
- [Upper bound lemma (Diaconis–Shahshahani)](../../../random-walks/random-walks-on-finite-groups/upper-bound-lemma.md)

## Sources

- OpenAI, [*Conditional coordinate sweeps and analytic transfer*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Conditional-coordinate-sweeps-and-analytic-transfer-September-26-2026/main.pdf), September 26, 2026, Theorem 1.1 and the last part of §7.
- OpenAI Math, [`BinarySweep.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BinarySweep.lean#L80-L101), third conjunct of `binary_sweep_contraction_and_mixing`; [scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md).
