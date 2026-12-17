# Polynomial method for quantum query complexity

**Setting.** Let $X = (x_0, \dots, x_{N-1}) \in \{0,1\}^N$ be a black box. A *quantum network with $T$ queries* acts on $m$ qubits, whose basis states are written $|i, b, z\rangle$ with $i$ the query index, $b$ one answer bit and $z$ an arbitrary workspace string, and consists of unitaries $U_0, O_1, U_1, \dots, U_{T-1}, O_T, U_T$, where each $U_j$ is an arbitrary unitary independent of $X$ and each query $O_j$ maps $|i, b, z\rangle$ to $|i, b \oplus x_i, z\rangle$. It starts in the basis state $|0\rangle$. Its output is the value observed on measuring the rightmost bit of the final state. A network *computes $f \colon \{0,1\}^N \to \{0,1\}$ exactly* if the output equals $f(X)$ with certainty for every $X$, and *with bounded error* if it equals $f(X)$ with probability at least $2/3$ for every $X$. A multilinear polynomial $p$ *represents* $f$ if $p(X) = f(X)$ for all $X \in \{0,1\}^N$, and *approximates* $f$ if $|p(X) - f(X)| \le 1/3$ for all $X \in \{0,1\}^N$. Write $\deg(f)$ for the least degree of a polynomial that represents $f$ and $\widetilde{\deg}(f)$ for the least degree of a polynomial that approximates $f$.

**Theorem.** For a quantum network with $T$ queries to a black box $X \in \{0,1\}^N$:

1. The final state is $\sum_k p_k(X) |k\rangle$ for complex-valued multilinear $N$-variate polynomials $p_k$ of degree at most $T$.
2. For every set $B$ of basis states, the probability that observing the final state yields a state in $B$ equals $P(X)$ for a real-valued multilinear polynomial $P$ of degree at most $2T$.
3. If the network computes $f$ exactly, then $T \ge \deg(f)/2$.
4. If the network computes $f$ with bounded error, then $T \ge \widetilde{\deg}(f)/2$.

## Depends on

- [Query algorithm](query-algorithm.md)
- [Bit oracle](bit-oracle.md)
- [Final state](final-amplitudes.md)
- [Output probability](output-prob.md)
- [Bounded-error computation](computes-within.md)

## Sources

- R. Beals, H. Buhrman, R. Cleve, M. Mosca and R. de Wolf, "Quantum lower bounds by polynomials", *Journal of the ACM* 48(4):778–797, 2001, <https://doi.org/10.1145/502090.502097>, arXiv:quant-ph/9802049, numbered as in arXiv version 3: Section 3.1 (represents, approximates, $\deg(f)$, $\widetilde{\deg}(f)$), Section 3.2 (quantum networks and their output), Lemma 4.1, Lemma 4.2, Theorem 4.3 and Theorem 4.8.
