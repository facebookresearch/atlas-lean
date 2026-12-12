# Parity needs $N/2$ quantum queries

**Theorem.** Let $N$ be even. Every quantum network that computes the parity of $N$ bits with error probability at most $1/3$ makes at least $N/2$ queries; that is, $Q_2(\mathrm{PARITY}) \ge N/2$.

Here a network with $T$ queries to a black box $X \in \{0,1\}^N$ and its bounded-error output are as in the [polynomial method](polynomial-method-bounds-on-quantum-query-complexity.md), and $\mathrm{PARITY}$ is $1$ exactly when the Hamming weight $|X|$ is odd.

## Depends on

- [Parity function](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/symmetrization-and-the-approximate-degree-of-par/parity-function.md)

## Proof depends on

- [Polynomial method for quantum query complexity](polynomial-method-bounds-on-quantum-query-complexity.md)
- [Approximate degree of parity](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/symmetrization-and-the-approximate-degree-of-par/le-total-degree-of-approx-parity-functio.md)

## Sources

- R. Beals, H. Buhrman, R. Cleve, M. Mosca and R. de Wolf, "Quantum lower bounds by polynomials", *Journal of the ACM* 48(4):778–797, 2001, <https://doi.org/10.1145/502090.502097>, arXiv:quant-ph/9802049, numbered as in arXiv version 3: Theorem 4.8, Lemma 6.3 and Proposition 6.4.
