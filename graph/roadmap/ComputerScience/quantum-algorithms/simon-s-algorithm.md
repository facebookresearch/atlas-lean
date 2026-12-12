# Simon's algorithm

Let $f : \{0,1\}^n \to \{0,1\}^n$ satisfy $f(x) = f(y)$ if and only if $y \in \{x, x \oplus s\}$, for an unknown nonzero $s \in \{0,1\}^n$. A quantum query to $f$ is the [value oracle](quantum-query-lower-bounds/value-oracle.md) that maps $|x\rangle|z\rangle$ to $|x\rangle|z \oplus f(x)\rangle$. One run of the circuit that applies the [Hadamard transform](deutsch-jozsa-and-bernstein-vazirani-algorithms/hadamard.md) $H^{\otimes n}$ to the first register of $|0^n\rangle|0^n\rangle$, makes one query, applies $H^{\otimes n}$ to the first register again and measures it, yields a uniformly random $y$ with $y \cdot s = 0 \pmod 2$. After an expected $O(n)$ runs the outcomes include $n - 1$ linearly independent vectors orthogonal to $s$, and solving the resulting linear system over $\mathbb{F}_2$ by Gaussian elimination determines $s$.

## Depends on

- [Value oracle](quantum-query-lower-bounds/value-oracle.md)
- [The $n$-qubit Hadamard transform](deutsch-jozsa-and-bernstein-vazirani-algorithms/hadamard.md)
- [Inner product of bit strings modulo two](deutsch-jozsa-and-bernstein-vazirani-algorithms/bit-dot.md)

## Proof depends on

- [Inner product of bit strings modulo two](deutsch-jozsa-and-bernstein-vazirani-algorithms/bit-dot.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §3.1 (Simon's problem and the query $|i, 0^n\rangle \mapsto |i, x_i\rangle$) and §3.2 (the algorithm, the uniformly random element of $\{j \mid s \cdot j = 0 \bmod 2\}$ and the expected number $O(n)$ of runs). <https://arxiv.org/pdf/1907.09415v6>
