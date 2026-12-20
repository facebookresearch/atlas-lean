# Decision LWE with a vector secret reduces to decision LWE with a matrix secret

Let $q\ge 2$ and $d,m,k\ge 1$ be integers, let $\sigma>0$, and write $\mathbb Z_q=\mathbb Z/q\mathbb Z$. Let $\chi_{q,\sigma}$ be the distribution on $\mathbb Z_q$ obtained by reducing the discrete Gaussian $D_\sigma$ modulo $q$, where $D_\sigma$ assigns each integer $t$ probability proportional to $\exp(-\pi t^2/\sigma^2)$. Draw $A\in\mathbb Z_q^{m\times d}$ and $S\in\mathbb Z_q^{d\times k}$ independently and uniformly. Independently of both, draw $E\in\mathbb Z_q^{m\times k}$ with independent entries of law $\chi_{q,\sigma}$. The matrix-secret decision problem compares $(A,AS+E)$ with $(A,U)$, where $U$ is independent of $A$ and uniform in $\mathbb Z_q^{m\times k}$ and all matrix operations are over $\mathbb Z_q$. The vector-secret decision problem is the same comparison with one secret column and one label column.

There is a single randomized oracle algorithm, with $q,d,m,k$ as inputs, that turns any randomized matrix-secret test with absolute acceptance-probability gap $\varepsilon$ into a vector-secret test with gap $\varepsilon/k$, using one call to the matrix-secret test. Its sampling consists only of independent uniform draws from $\mathbb Z_q$ and $\{0,\ldots,k-1\}$ and independent draws from $\chi_{q,\sigma}$, supplied directly as residues. Outside the test call and these sampling operations, its running time is bounded by a fixed polynomial in $d$, $m$, $k$, and $\lceil\log_2 q\rceil$.

## Depends on

- [Decision learning-with-errors assumption](../../hardness-assumptions/learning-with-errors.md)
- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Distinguishing advantage](../../../security-games/games-and-advantages/advantage.md)
- [Probabilistic polynomial-time Turing machines](../../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)

## Proof depends on

None.

## Sources

- Daniele Micciancio, "On the Hardness of Learning With Errors with Binary Secrets", Theory of Computing 14(13):1–17 (2018), https://doi.org/10.4086/toc.2018.v014a013, Section 2.4, Definition 2.8 and Lemma 2.9, pp. 8–9.
