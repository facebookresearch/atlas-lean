# Klauck–Špalek–de Wolf: strong direct product theorem for quantum search

Klauck, Špalek and de Wolf proved that a quantum algorithm solving $k$ independent search instances of size $n$ with at most a small constant times $k\sqrt{n}$ queries succeeds with probability only exponentially small in $k$, and derived quantum time-space tradeoffs for sorting and for Boolean matrix-vector multiplication.

**Theorem (Klauck–Špalek–de Wolf, 2007).** Queries are to the standard bit oracle of the input, and a $T$-query algorithm has success probability at least $\sigma$ if its output is correct with probability at least $\sigma$ on every allowed input.

1. (Direct product for search.) For $n, k \ge 1$, an instance of $\mathrm{Search}_n^{(k)}$ is a string $x = (x^{(1)}, \dots, x^{(k)}) \in (\{0,1\}^n)^k$ of total length $kn$ in which every block $x^{(i)}$ has Hamming weight exactly $1$; the task is to output the positions of all $k$ ones. For every $\gamma > 0$ there are constants $\alpha > 0$ and $n_0$ such that for all $n \ge n_0$ and all $k \ge 1$, every quantum algorithm for $\mathrm{Search}_n^{(k)}$ with $T \le \alpha k \sqrt{n}$ queries has success probability at most $2^{-\gamma k}$.
2. (Sorting.) In the circuit model with oracle access to the $N$ input numbers, in which outputs are written at predefined gates and the circuit works on $S$ qubits, every quantum circuit that sorts $N$ numbers with success probability at least $2/3$ using $T$ queries satisfies $T^2 S = \Omega(N^3)$.
3. (Matrix-vector product.) In the same model, for every $N$ there is a Boolean $N \times N$ matrix $A$ (fixed and known to the circuit) such that every quantum circuit that computes the Boolean product $Ab$ for an input vector $b \in \{0,1\}^N$ with success probability at least $2/3$, using $T$ queries to $b$ and space $S = o(N/\log N)$, satisfies $T^2 S = \Omega(N^3)$.

The large-$n$ hypothesis in part 1 is needed: for $n = 1$ the unique answer is known without any query.

## Expansion

The core is a threshold version for sparse inputs: a $k$-threshold algorithm on $N$ bits outputs $0$ with certainty when $|x| < k$ and $1$ with probability at least $\sigma$ when $|x| = k$. By the polynomial method its acceptance probability is a polynomial of degree at most $2T$, symmetrized to a univariate polynomial $p$ with $p(i) = 0$ for $i < k$, $p(k) \ge \sigma$ and $p(i) \in [0, 1]$ for $i \le N$. Dividing $p$ by $\prod_{j < k}(x - j)$ and combining the Coppersmith–Rivlin bound for polynomials bounded at integer points with the extremality of Chebyshev polynomials (the source's Lemma 11, which needs an integer $C$ with $1 \le C < N - k$) gives $\sigma \le 2^{-\gamma k}$ when $T \le \alpha \sqrt{kN}$ and $N$ is large compared with $k$. Search on $k$ blocks reduces to this with $N = kn$ and threshold $k/2$, after a random permutation of positions and $k$ extra verification queries. For sorting, slice the circuit into $T/(\alpha\sqrt{SN})$ slices; a slice that writes $k > S$ consecutive outputs, started from the completely mixed state on $S$ qubits, would be a $k$-threshold algorithm with success at least $\frac23 2^{-S}$, so each slice writes $O(S)$ outputs. The matrix-vector bound uses the same slicing on $k/2$ disjoint OR instances embedded in rows of a suitable fixed matrix.

Key unstated prerequisites needed before this node is ready for formalization:

- The polynomial method: acceptance probabilities of $T$-query algorithms are polynomials of degree at most $2T$, and their symmetrization.
- The Coppersmith–Rivlin bound, Chebyshev extremality, and Paturi's estimate $T_d(1 + \mu) \le e^{2d\sqrt{2\mu + \mu^2}}$.
- The circuit model with space bound and predefined output gates, and the slicing argument.

## Depends on

- [Lower bound for quantum search (BBBV)](../lower-bound-for-quantum-search/mul-card-le-of-forall-success.md)
- [Polynomial method for quantum query complexity](polynomial-method-for-quantum-query-complexity.md)

## Proof depends on

- [Lower bound for quantum search (BBBV)](../lower-bound-for-quantum-search/mul-card-le-of-forall-success.md)
- [Polynomial method for quantum query complexity](polynomial-method-for-quantum-query-complexity.md)

## Sources

- H. Klauck, R. Špalek and R. de Wolf, “Quantum and Classical Strong Direct Product Theorems and Optimal Time‐Space Tradeoffs”, *SIAM Journal on Computing* 36(5) (2007), 1472–1493, [doi:10.1137/05063235x](https://doi.org/10.1137/05063235x) (Section 4: Lemma 11, Theorem 12 (threshold algorithms) and Theorem 13 (strong direct product theorem for search); Theorem 20 (sorting) and Theorem 22 (Boolean matrix-vector product); numbering of the author version [arXiv:quant-ph/0402123](https://arxiv.org/abs/quant-ph/0402123)).
