# Uniform total-variation bound for Thorp sweeps, as a statement

This is the statement that there is a real $P\ge2$ such that, for every integer $d\ge1$, every integer $v$ with $2v\ge P$, and every deterministic initial deck of size $N=2^d$, the distribution of the full permutation after $v$ independent forward Thorp sweeps is within total-variation distance $\tfrac12 N^{-5}$ of uniform. Each sweep consists of $d$ physical steps, and total variation is half the sum of the absolute differences of the probabilities.

Morris (2013) showed "that if $n$ is a power of 2 then the mixing time of the Thorp shuffle is $O(\log^3 n)$. Previously, the best known bound was $O(\log^4 n)$." (Combin. Probab. Comput. 22 (2013), abstract). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "Random-subspace tests and trace smoothing for coordinate sweeps" (OpenAI Math Release preprint OAI:Random-subspace-tests-and-trace-smoothing-for-coordinate-sweeps-September-26-2026, September 26, 2026, Theorem 1.1). The source is a preprint; no published version is listed.

## Depends on

- [Physical Thorp pair steps and Specht Fourier averages](physical-thorp-step-and-specht-averages.md)

## Expansion

Separate the tail estimate from the distance estimate. Keep the integer sweep count arbitrary subject to $2v\ge P$, the normalization of the distance and the deterministic starting deck.

## Sources

- [Comparator statement: `MainStatement`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CoordinateTrace.lean#L360-L364), proved as `OAI.ThorpNine.Harmonic.Thorp.LowPlanes.regular_trace_smoothing`, in the formal development in the openai/math repository at commit fd4aeeb2, with its [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CoordinateTrace.json). An external certificate record lists a kernel check of this development (`CoordinateTrace`): <https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json>.
- B. Morris, "Improved mixing time bounds for the Thorp shuffle", *Combinatorics, Probability and Computing* 22 (2013), 118–132, <https://doi.org/10.1017/S0963548312000478>: abstract; read in [arXiv:0912.2759](https://arxiv.org/abs/0912.2759).
- OpenAI, "Random-subspace tests and trace smoothing for coordinate sweeps", OpenAI Math Release preprint OAI:Random-subspace-tests-and-trace-smoothing-for-coordinate-sweeps-September-26-2026, September 26, 2026, Theorem 1.1 (p. 2), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Random-subspace-tests-and-trace-smoothing-for-coordinate-sweeps-September-26-2026/paper.pdf>. The source is a preprint; no published version is listed.
