# Polynomial multiplication in O(n log n) field operations by evaluation and interpolation at roots of unity

Over a field containing a primitive $N$-th root of unity, with $N$ the power of two between $2n$ and $4n$, two polynomials with $n$ coefficients are multiplied with $O(n \log n)$ field operations: evaluate both at the $N$-th roots of unity by the fast Fourier transform, multiply the values, and interpolate by the inverse transform.

Let $F$ be a field. Operations are counted with [arithmetic circuits](../../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md) over $F$: each gate is one addition, subtraction or multiplication of two operands, an operand being a constant of $F$, an input or an earlier gate, and the size of a circuit is its number of gates; constants are free. For an integer $n \ge 1$, a circuit with inputs $a_0, \dots, a_{n-1}, b_0, \dots, b_{n-1}$ and outputs indexed by $\{0, \dots, 2n - 2\}$ *multiplies polynomials with $n$ coefficients* if, for every choice of the inputs in $F$, its [value](../../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/evaluate-3.md) at every output $k$ is

$$
c_k = \sum_{\substack{0 \le i, j < n \\ i + j = k}} a_i b_j ,
$$

the coefficient of $X^k$ in $\bigl(\sum_{i<n} a_i X^i\bigr)\bigl(\sum_{j<n} b_j X^j\bigr)$. A primitive $N$-th root of unity is an $\omega \in F$ with $\omega^N = 1$ and $\omega^m \ne 1$ for $0 < m < N$.

**Theorem.** There is a constant $C > 0$ such that for every field $F$, every integer $n \ge 2$, the power of two $N$ with $2n \le N < 4n$, and every primitive $N$-th root of unity $\omega \in F$, some arithmetic circuit over $F$ of size at most $C\, n \log_2 n$ multiplies polynomials with $n$ coefficients.

## Depends on

- [Arithmetic circuit](../../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md)
- [Circuit evaluation](../../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/evaluate-3.md)

## Proof depends on

- [Inverting the discrete Fourier transform at a primitive root of unity in a field](dft-inversion-at-a-primitive-root-of-unity.md)
- [The coefficients of a product are the inverse DFT of the product of the DFTs](polynomial-product-from-dfts-over-a-field.md)
- [The radix-two FFT computes the DFT over a field with O(N log N) field operations](fft-circuit-for-the-dft-over-a-field.md)

## Proof outline

The circuit has the powers of $\omega$ and the element $N^{-1}$ among its constants; $N \cdot 1_F \ne 0$ by the [inversion of the discrete Fourier transform](dft-inversion-at-a-primitive-root-of-unity.md). Pad both coefficient vectors with zeros to length $N$. Compute $\mathrm{DFT}_\omega(a)$ and $\mathrm{DFT}_\omega(b)$ by the [FFT circuit](fft-circuit-for-the-dft-over-a-field.md), multiply them entrywise with $N$ gates, apply the FFT circuit for $\omega^{-1}$, which is again a primitive $N$-th root of unity, and multiply each entry by the constant $N^{-1}$ with $N$ more gates. By the [product formula](polynomial-product-from-dfts-over-a-field.md), output $k < 2n - 1$ is then $c_k$. The size is at most $3 C' N \log_2 N + 2N$ for the constant $C'$ of the FFT circuit, which is $O(n \log n)$ because $N < 4n$. This is Sutherland's Corollary 3.31 for $R = F$, whose hypothesis $2 \in R^\times$ holds since $N \cdot 1_F \ne 0$ and $N$ is even; the algorithm performs no tests on the data, so for fixed $n$ and $\omega$ it is an arithmetic circuit. Over $\mathbb{C}$ the FFT procedure is stated in [FFT linear convolution returns the product polynomial (MIT/CLRS sign)](fft-polynomial-fft-linear-std-add-char-o.md), with its cost in [Cost bound for FFT linear convolution](fft-linear-time-le.md).

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture #3, "Finite field arithmetic", Massachusetts Institute of Technology, Fall 2023, [lecture notes](https://math.mit.edu/classes/18.783/2023/LectureNotes3.pdf) (PDF of 3 October 2023), §3.4.3, p. 12: Corollary 3.31 with its proof (for a commutative ring $R$ containing a primitive $n$-th root of unity, $n = 2^k$ and $2 \in R^\times$, two polynomials in $R[x]$ of degree less than $n/2$ are multiplied using $O(n \log n)$ operations in $R$).
- J. Erickson, *Algorithms*, lecture notes, Appendix A "Fast Fourier Transforms", version of 4 September 2022, [notes](https://jeffe.cs.illinois.edu/teaching/algorithms/notes/A-fft.pdf), §A.8 and Figure A.4 (the case $F = \mathbb{C}$: two polynomials given by $m$ and $n$ coefficients are multiplied in $\Theta((m + n)\log(m + n))$ arithmetic operations).
- V. Shoup, *A Computational Introduction to Number Theory and Algebra*, second edition, Cambridge University Press, 2009; read in the [author's version 2](https://shoup.net/ntb/ntb-v2.pdf): Exercises 17.21–17.23, which set the multiplication of polynomials with at most $\ell$ coefficients, using a primitive $2^n$-th root of unity with $2\ell \le 2^n < 4\ell$ and $O(\ell \operatorname{len}(\ell))$ operations in $R$, as exercises; cited beside the sources above.
