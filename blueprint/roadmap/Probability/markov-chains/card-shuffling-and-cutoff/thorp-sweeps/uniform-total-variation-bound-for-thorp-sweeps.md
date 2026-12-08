# Uniform total-variation bound for Thorp sweeps

There is a real $P\ge2$ such that, for every integer $d\ge1$, every integer $v$ with $2v\ge P$, and every deterministic initial deck of size $N=2^d$, the distribution of the full permutation after $v$ independent forward Thorp sweeps is within total-variation distance $\tfrac12 N^{-5}$ of uniform. Each sweep consists of $d$ physical steps, and total variation is half the sum of the absolute differences of the probabilities.

## Depends on

- [Physical Thorp pair steps and Specht Fourier averages](physical-thorp-step-and-specht-averages.md)

## Proof depends on

The uniform operator-norm tail bound over nontrivial Specht blocks and its transfer to full-deck total variation, as used by `uniform_tail_bound` and `distance_of_tail_bound` in the checked solution.

## Expansion

Separate the tail estimate from the distance estimate. Keep the integer sweep count arbitrary subject to $2v\ge P$, the normalization of the distance and the deterministic starting deck. This is the total-variation clause of the checked `MainStatement`, with the same witness as its trace clause, not an implication from an arbitrary regular-trace estimate.

## Sources

- [Named solution `OAI.ThorpNine.Harmonic.Thorp.LowPlanes.regular_trace_smoothing`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpRouting/RegularTrace.lean#L69-L87) and [its Lean statement `MainStatement`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CoordinateTrace.lean#L360-L364), at the certified release.
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CoordinateTrace.json); [recorded kernel checks](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) (`CoordinateTrace`); [successful check job](https://github.com/carlostoledo1891/cert-machine/actions/runs/38051470892/job/114211363967).
- OpenAI, [*Random-subspace tests and trace smoothing for coordinate sweeps*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Random-subspace-tests-and-trace-smoothing-for-coordinate-sweeps-September-26-2026/paper.pdf), unrefereed preprint, Theorem 1.1 (p. 2), for the mathematical formulation.
