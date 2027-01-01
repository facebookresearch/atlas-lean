# Symmetric functions and the acceptance polynomial of a quantum network

**Theorem.** Let a quantum network with $T$ queries to a black box $X \in \{0,1\}^N$ be given, and let $P$ be the real multilinear polynomial of degree at most $2T$ giving the probability that its output is $1$ on the black box $X$. Its symmetrization $P^{\mathrm{sym}}(X) = \frac{1}{N!}\sum_{\pi \in S_N} P(\pi(X))$ is the average of the acceptance probabilities over the permutations of the input, and there is a polynomial $r \colon \mathbb{R} \to \mathbb{R}$ of degree at most $2T$ with $P^{\mathrm{sym}}(X) = r(|X|)$ for every $X \in \{0,1\}^N$, where $|X|$ is the Hamming weight. If the network computes a symmetric function $f(X) = F(|X|)$ with error probability at most $1/3$, then $|r(k) - F(k)| \le 1/3$ for $k = 0, 1, \dots, N$.

## Depends on

- [Symmetrization of a polynomial](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/symmetrization-and-the-approximate-degree-of-par/symmetrize.md)
- [Hamming weight](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/symmetrization-and-the-approximate-degree-of-par/hamming-weight.md)

## Proof depends on

- [Polynomial method for quantum query complexity](polynomial-method-bounds-on-quantum-query-complexity.md)

## Sources

- R. Beals, H. Buhrman, R. Cleve, M. Mosca and R. de Wolf, "Quantum lower bounds by polynomials", *Journal of the ACM* 48(4):778–797, 2001, <https://doi.org/10.1145/502090.502097>, arXiv:quant-ph/9802049, numbered as in arXiv version 3: Lemma 3.2 (Minsky–Papert) and Lemma 4.2, and the symmetrization step in the proof of Lemma 6.3.
- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Section 11.2 (applications of the polynomial method: symmetrizing a polynomial that approximates a symmetric function within $1/3$ gives a univariate polynomial of no larger degree that still approximates it).
