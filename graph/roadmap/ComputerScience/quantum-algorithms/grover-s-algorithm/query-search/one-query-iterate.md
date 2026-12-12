# The one-query Grover iterate

Let $n$ be a nonnegative integer, $N=2^n$, and $x\in\{0,1\}^N$. Index the computational
basis of the $n$-qubit register by the $n$-bit strings $i$. The phase query is
$O_x|i\rangle=(-1)^{x_i}|i\rangle$. Write $W=H^{\otimes n}$ for the Hadamard transform
and $O_0=I-2|0^n\rangle\langle 0^n|$ for the fixed operator that negates **only**
$|0^n\rangle$. The Grover iterate is the unitary

$$
G_x=-W O_0 W O_x.
$$

Its circuit makes one call to $O_x$, followed by the input-independent unitary $-W O_0 W$.
A run of $k\ge 0$ iterations prepares the uniform state $|U\rangle=W|0^n\rangle$, applies
$G_x$ exactly $k$ times, and measures in the computational basis.

## Depends on

- [Run of a query algorithm](../../lower-bound-for-quantum-search/query-run.md)
- [Phase oracle](../../deutsch-jozsa-and-bernstein-vazirani-algorithms/phase-oracle.md)
- [The Hadamard transform](../../deutsch-jozsa-and-bernstein-vazirani-algorithms/hadamard.md)
- [Uniform amplitude vector](../uniform-amplitude.md)

## Proof depends on

None.

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/pdf/1907.09415v6), §7.2, equation (7.1) and Figure 7.1. The reflection denoted $R_0$ there is $-O_0$ here.
- G. Brassard, P. Høyer, M. Mosca and A. Tapp, “Quantum amplitude amplification and estimation,” *Contemporary Mathematics* **305** (2002), 53–74; [arXiv:quant-ph/0005055v1](https://arxiv.org/pdf/quant-ph/0005055v1), §2, equation (1) and the Walsh–Hadamard specialization after Theorem 2.
