# Hardness of Learning Parity with Noise (LPN)

For a constant noise rate $\tau\in(0,1/2)$, does every algorithm that recovers the secret of learning parity with noise in dimension $n$ need time $2^{\Omega(n/\log n)}$, or at least superpolynomial time in $n$?

**Conjecture.** Fix $\tau\in(0,1/2)$. For $s\in\mathbb{F}_2^n$, the LPN oracle $O_{s,\tau}$ returns on each call an independent sample $(a,\langle a,s\rangle+e)$ with $a$ uniform in $\mathbb{F}_2^n$ and $e\in\mathbb{F}_2$ equal to $1$ with probability $\tau$ (see [learning parity with noise](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/learning-parity-with-noise.md)). An algorithm $\mathcal{A}$ solves search LPN in time $t(n)$ if, for every $s$, $\mathcal{A}^{O_{s,\tau}}(1^n)$ runs for at most $t(n)$ steps (each oracle call counting as one step) and outputs $s$ with probability at least $1/2$.

- (Standard form.) No algorithm solves search LPN with noise rate $\tau$ in time polynomial in $n$.
- (Strong form.) There is a constant $c=c(\tau)>0$ such that every algorithm solving search LPN with noise rate $\tau$ takes time at least $2^{cn/\log n}$ for all large $n$.

The noise rate is a constant; for $\tau=0$ Gaussian elimination recovers $s$ from $O(n)$ samples, and noise rates tending to $0$ with $n$ give different, easier regimes.

## Depends on

- [Learning parity with noise](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/learning-parity-with-noise.md)

## Proof depends on

None.

## What would settle it

For the noise rate $\tau$ fixed in the conjecture, an algorithm solving search LPN with that same rate $\tau$ in time $2^{o(n/\log n)}$ refutes the strong form, and one running in polynomial time refutes the standard form. Results transfer only toward smaller rates: from samples of rate $\tau'<\tau$, flipping each label independently with probability $(\tau-\tau')/(1-2\tau')$ yields samples of rate exactly $\tau$, so an algorithm for rate $\tau$ also solves every rate $\tau'<\tau$ with the same time bound up to polynomial factors, while an algorithm for a smaller rate says nothing about $\tau$. The conjecture is usually asserted for every constant $\tau\in(0,1/2)$; it then fails as soon as it fails for one such rate. A proof of either form would in particular show P $\ne$ NP, because a secret agreeing with all but about a $\tau$ fraction of polynomially many samples can be verified in polynomial time; partial evidence therefore comes from lower bounds in restricted models, such as statistical-query algorithms.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. The algorithm of Blum, Kalai and Wasserman solves LPN with constant noise rate in time and sample complexity $2^{O(n/\log n)}$ (see [the BKW algorithm](../../../../machine-learning/cryptographic-hardness-of-learning/bkw-algorithm-for-learning-parity-with-noise.md)), so the strong form says this is optimal up to the constant in the exponent. Lyubashevsky trades samples for time, using $n^{1+\varepsilon}$ samples and time $2^{O(n/\log\log n)}$. Parities are hard for statistical-query algorithms, so faster algorithms must use the samples in a non-statistical way.

## Sources

- A. Blum, A. Kalai and H. Wasserman, "Noise-tolerant learning, the parity problem, and the statistical query model", *Journal of the ACM* 50(4) (2003), [doi:10.1145/792538.792543](https://doi.org/10.1145/792538.792543).
- V. Lyubashevsky, "The parity problem in the presence of noise, decoding random linear codes, and the subset sum problem", APPROX-RANDOM 2005, [doi:10.1007/11538462_32](https://doi.org/10.1007/11538462_32).
- A. Blum, M. Furst, M. Kearns and R. J. Lipton, "Cryptographic primitives based on hard learning problems", CRYPTO 1993, LNCS 773 (1994).
