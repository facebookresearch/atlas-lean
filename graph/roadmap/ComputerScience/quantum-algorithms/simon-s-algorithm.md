# Simon's algorithm

Let $f : \{0,1\}^n \to \{0,1\}^n$ satisfy $f(x) = f(y)$ if and only if $y \in \{x, x \oplus s\}$, for an unknown nonzero $s \in \{0,1\}^n$. A quantum query to $f$ is the [value oracle](quantum-query-lower-bounds/value-oracle.md) that maps $|x\rangle|z\rangle$ to $|x\rangle|z \oplus f(x)\rangle$. One run of the circuit that applies the [Hadamard transform](deutsch-jozsa-and-bernstein-vazirani-algorithms/hadamard.md) $H^{\otimes n}$ to the first register of $|0^n\rangle|0^n\rangle$, makes one query, applies $H^{\otimes n}$ to the first register again and measures it, yields a uniformly random $y$ with $y \cdot s = 0$. After an expected $O(n)$ runs the outcomes include $n - 1$ linearly independent vectors $y$ with $y \cdot s = 0$, and $s$ is the unique nonzero solution of the linear system $y_i \cdot s = 0$, which Gaussian elimination over $\mathbb{F}_2$ finds.

## Depends on

- [Value oracle](quantum-query-lower-bounds/value-oracle.md)
- [The $n$-qubit Hadamard transform](deutsch-jozsa-and-bernstein-vazirani-algorithms/hadamard.md)
- [Inner product of bit strings modulo two](deutsch-jozsa-and-bernstein-vazirani-algorithms/bit-dot.md)
- [Positive-operator-valued measurements and the Born rule](../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

None.

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §3.1 (Simon's problem) and §3.2 (the algorithm, the uniformly random element of $\{j \mid s \cdot j = 0 \bmod 2\}$ and the expected number $O(n)$ of runs). <https://arxiv.org/pdf/1907.09415v6>
