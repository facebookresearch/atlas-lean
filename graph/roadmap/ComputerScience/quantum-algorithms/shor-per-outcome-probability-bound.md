# Shor per-outcome probability bound (asymptotic source form)

For every $\varepsilon > 0$ there is a natural number $N_0$ such that the following holds. Let $N \ge \max(N_0, 1)$, let $x$ be a unit of $\mathbb{Z}/N\mathbb{Z}$ of order $r$, and let $q$ be a natural number with $N^2 \le q$. In Shor's period-finding state $q^{-1/2} \sum_{a=0}^{q-1} \lvert a \rangle \lvert x^a \rangle$, apply the [quantum Fourier transform](../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix.md) modulo $q$ to the first register and measure both registers; the outcome $(c, y)$, with $0 \le c < q$ and $y \in \mathbb{Z}/N\mathbb{Z}$, then has probability

$$
\Bigl\lvert \frac{1}{q} \sum_{\substack{0 \le a < q \\ x^a = y}} e^{2\pi i a c / q} \Bigr\rvert^2 .
$$

For every $0 \le c < q$, every $0 \le k < r$ and every integer $d$ with $-r/2 \le rc - dq \le r/2$, the outcome $(c, x^k)$ has probability at least $(4/\pi^2 - \varepsilon)/r^2$.

This is an asymptotic statement, as in the source: the threshold $N_0$ is not given explicitly; a version with a stated constant and threshold is a separate page. It holds in particular for Shor's choice of $q$, the power of $2$ with $N^2 \le q < 2N^2$.

## Remarks

The source's claims beyond the statement above. Shor writes that the probability "that we see any particular state c, x^k (mod n) with {rc}_q ≤ r/2 … is thus asymptotically bounded below by 4/(π²r²), and so is at least 1/3r² for sufficiently large n" (Section 5, before (5.11)).

## Sources

- P. W. Shor, "Polynomial-Time Algorithms for Prime Factorization and Discrete Logarithms on a Quantum Computer", *SIAM J. Comput.* 26 (1997), arXiv:quant-ph/9508027v2, <https://arxiv.org/pdf/quant-ph/9508027>: Section 5, the lower bound "asymptotically bounded below by 4/(π² r²)" on the probability of each state $(c, x^k \bmod n)$, and conditions (5.11) and (5.12).
