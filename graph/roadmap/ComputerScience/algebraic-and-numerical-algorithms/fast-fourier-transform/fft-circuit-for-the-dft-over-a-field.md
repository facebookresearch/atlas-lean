# The radix-two FFT computes the DFT over a field with O(N log N) field operations

For $N = 2^k$, the discrete Fourier transform of length $N$ at a primitive $N$-th root of unity in any field is computed by an arithmetic circuit with $O(N \log N)$ additions, subtractions and multiplications, uniformly in the field.

Let $F$ be a field and $N \ge 1$ an integer. A primitive $N$-th root of unity is an $\omega \in F$ with $\omega^N = 1$ and $\omega^m \ne 1$ for $0 < m < N$, and the discrete Fourier transform of $x \in F^N$ at $\omega$ has entries $\mathrm{DFT}_\omega(x)_j = \sum_{l=0}^{N-1} \omega^{jl} x_l$ for $0 \le j < N$. Operations are counted with [arithmetic circuits](../../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md) over $F$: each gate is one addition, subtraction or multiplication of two operands, an operand being a constant of $F$, an input or an earlier gate, and the size of a circuit is its number of gates; constants, such as the powers of $\omega$, are free. A circuit with inputs and outputs indexed by $\{0, \dots, N - 1\}$ *computes* $\mathrm{DFT}_\omega$ if, for every input $x \in F^N$, its [value](../../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/evaluate-3.md) at every output $j$ is $\mathrm{DFT}_\omega(x)_j$.

**Theorem.** There is a constant $C > 0$ such that for every field $F$, every integer $k \ge 1$ and every primitive $2^k$-th root of unity $\omega \in F$, with $N = 2^k$, some arithmetic circuit over $F$ of size at most $C \cdot N \cdot k$ computes $\mathrm{DFT}_\omega$.

## Depends on

- [Arithmetic circuit](../../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md)
- [Circuit evaluation](../../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/evaluate-3.md)

## Proof depends on

None.

## Proof outline

Sutherland's radix-two algorithm writes $f = g + X^{N/2} h$ with $g$ and $h$ of degree less than $N/2$, forms $r = g + h$ and $s = (g - h) \cdot (\omega^0, \dots, \omega^{N/2-1})$ entrywise, recursively transforms $r$ and $s$ at the primitive $(N/2)$-th root $\omega^2$, and interleaves the results; correctness uses $\omega^{N/2} = -1$ (Theorem 3.30). It takes the powers of $\omega$ as given and performs no tests on the data, so for fixed $k$ and $\omega$ it is an arithmetic circuit with those powers as constants, and its operation count $T(N) = 2T(N/2) + O(N) = O(N \log N)$ bounds the size of that circuit. The same count holds for the decimation-in-time recursion of the [radix-two FFT](fft.md), whose [ring operations](ring-operations-of-the-radix-two-fft-executor/fft-r-time-le.md) are at most $3 \cdot 2^k \cdot k$ over every commutative ring.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture #3, "Finite field arithmetic", Massachusetts Institute of Technology, Fall 2023, [lecture notes](https://math.mit.edu/classes/18.783/2023/LectureNotes3.pdf) (PDF of 3 October 2023), §3.4.3, pp. 11–12: the algorithm "Fast Fourier Transform (FFT)" for a commutative ring containing a primitive $n$-th root of unity with $n = 2^k$, the operation count $T(n) = 2T(n/2) + O(n) = O(n \log n)$ in operations of the ring, and Theorem 3.30 (the algorithm outputs $\mathrm{DFT}_\omega(f)$) with its proof.
- J. Erickson, *Algorithms*, lecture notes, Appendix A "Fast Fourier Transforms", version of 4 September 2022, [notes](https://jeffe.cs.illinois.edu/teaching/algorithms/notes/A-fft.pdf), §§A.4–A.5 and Figure A.1 (the case $F = \mathbb{C}$, $\omega = e^{2\pi i/n}$, with running time $T(n) = 2T(n/2) + \Theta(n) = \Theta(n \log n)$, each arithmetic operation taking $O(1)$ time as footnote 1 assumes).
