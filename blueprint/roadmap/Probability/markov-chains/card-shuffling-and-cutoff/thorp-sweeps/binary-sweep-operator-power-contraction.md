# Operator-norm contraction for a binary coordinate sweep

Let $d\ge 1$, let $G_d$ be the symmetric group of the slots $\{0,1\}^d$, and let $\mu_d$ be the probability mass function of one binary coordinate sweep in increasing coordinate order. For a unitary irreducible complex representation $\rho$ of $G_d$ of dimension $D$, put $K_{d,\rho}=\sum_{\pi\in G_d}\mu_d(\pi)\rho(\pi)$. There are absolute constants $g>0$ and $d_0\ge 1$ such that for every $d\ge d_0$ and every such $\rho$, $\|K_{d,\rho}\|_{\mathrm{op}}\le D^{-g}$.

## Depends on

- [Coordinate-fiber sweeps on the binary cube](binary-sweep-step-law.md)
- [Fourier transform on a finite group](../../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/fourier.md)

## Proof depends on

- [Conditional sweep moments on perturbed product grids](conditional-perturbed-grid-moments.md)
- [Boundary maximum principle for subharmonic functions](../../../../Analysis/potential-theory/subharmonic-functions/subharmonic-boundary-maximum-principle.md)
- [Jensen's inequality for the logarithm of an analytic function](../../../../Analysis/not-yet-classified/log-norm-le-circle-average-log-norm.md)

## Sources

- OpenAI, [*Conditional coordinate sweeps and analytic transfer*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Conditional-coordinate-sweeps-and-analytic-transfer-September-26-2026/main.pdf), September 26, 2026, Theorem 1.1 and §7, equation (25).
- OpenAI Math, [`BinaryContractionTarget` in `BinarySweep.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BinarySweep.lean#L55-L59), the first conjunct of [`binary_sweep_contraction_and_mixing`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BinarySweep.lean#L95-L101); [scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md).
