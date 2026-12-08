# The sign of a binary coordinate sweep has mean zero

Let $d\ge 1$. If $\Pi$ is the random permutation of the slots $\{0,1\}^d$ obtained by one binary coordinate sweep, then $\mathbb E[\operatorname{sgn}(\Pi)]=0$.

## Depends on

- [Coordinate-fiber sweeps on the binary cube](binary-sweep-step-law.md)
- [Sign and the alternating group on a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md)

## Sources

- OpenAI, [*Conditional coordinate sweeps and analytic transfer*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Conditional-coordinate-sweeps-and-analytic-transfer-September-26-2026/main.pdf), September 26, 2026, Theorem 1.1 and §7, the sign argument preceding the Plancherel bound.
- OpenAI Math, [the second conjunct of the comparator statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BinarySweep.lean#L95-L100) and the [proved theorem `OAI.binary_sweep_contraction_and_mixing`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BinarySweep/Main.lean#L10-L15).
- [Comparator configuration for the named theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BinarySweep.json) and the [cert-machine verification record, `BinarySweep` entry](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json). The [successful `check (BinarySweep)` job](https://github.com/carlostoledo1891/cert-machine/actions/runs/38040214623/job/114178834734) reports acceptance by both Lean's kernel and nanoda.
