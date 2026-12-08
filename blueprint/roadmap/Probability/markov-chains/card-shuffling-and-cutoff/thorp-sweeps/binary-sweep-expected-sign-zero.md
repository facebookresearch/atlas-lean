# The sign of a binary coordinate sweep has mean zero

Let $d\ge 1$. If $\Pi$ is the random permutation of the slots $\{0,1\}^d$ obtained by one binary coordinate sweep, then $\mathbb E[\operatorname{sgn}(\Pi)]=0$. Equivalently, even and odd permutations each have total probability $1/2$.

## Depends on

- [Coordinate-fiber sweeps on the binary cube](binary-sweep-step-law.md)
- [Sign and the alternating group on a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md)

## Sources

- OpenAI, [*Conditional coordinate sweeps and analytic transfer*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Conditional-coordinate-sweeps-and-analytic-transfer-September-26-2026/main.pdf), September 26, 2026, Theorem 1.1 and §7, the sign argument preceding the Plancherel bound. Pair the choices of all switches by toggling a single fair switch.
- OpenAI Math, [`BinarySweep.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BinarySweep.lean#L93-L101), second conjunct of `binary_sweep_contraction_and_mixing`.
