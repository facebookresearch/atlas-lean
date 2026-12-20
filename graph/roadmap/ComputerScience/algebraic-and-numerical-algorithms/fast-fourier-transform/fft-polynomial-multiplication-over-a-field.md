# Polynomial multiplication in $O(n \log n)$ field operations by evaluation and interpolation at roots of unity

Over a field containing a primitive $N$-th root of unity, with $N$ the power of two satisfying $2n \le N < 4n$, two polynomials with $n$ coefficients are multiplied with $O(n \log n)$ field operations: evaluate both at the $N$-th roots of unity by the fast Fourier transform, multiply the values, and interpolate by the inverse transform.

Let $F$ be a field. For an integer $n \ge 1$ and $a_0, \dots, a_{n-1}, b_0, \dots, b_{n-1} \in F$, the product of $\sum_{i<n} a_i X^i$ and $\sum_{j<n} b_j X^j$ has the coefficients

$$
c_k = \sum_{\substack{0 \le i, j < n \\ i + j = k}} a_i b_j , \qquad 0 \le k \le 2n - 2 .
$$

A primitive $N$-th root of unity is an $\omega \in F$ with $\omega^N = 1$ and $\omega^m \ne 1$ for $0 < m < N$; for such an $\omega$, $N \cdot 1_F \ne 0$ ([inversion of the discrete Fourier transform](dft-inversion-at-a-primitive-root-of-unity.md)).

**Theorem.** There is a constant $C > 0$ such that for every field $F$, every integer $n \ge 2$, the power of two $N$ with $2n \le N < 4n$, and every primitive $N$-th root of unity $\omega \in F$, the coefficients $c_0, \dots, c_{2n-2}$ are computed from $a_0, \dots, a_{n-1}, b_0, \dots, b_{n-1}$ with at most $C\, n \log_2 n$ operations in $F$: apply the [radix-two FFT](fft-operation-count-over-a-field.md) at $\omega$ to both coefficient vectors padded with zeros to length $N$, multiply the two transforms entrywise, apply the radix-two FFT at $\omega^{-1}$, and multiply each entry by $N^{-1}$.

## Depends on

- [Inverting the discrete Fourier transform at a primitive root of unity in a field](dft-inversion-at-a-primitive-root-of-unity.md)
- [The radix-two FFT computes the DFT over a field with $O(N \log N)$ field operations](fft-operation-count-over-a-field.md)

## Proof depends on

- [The coefficients of a product are the inverse DFT of the product of the DFTs](polynomial-product-from-dfts-over-a-field.md)

## Proof outline

Since $N \cdot 1_F \ne 0$, $N^{-1}$ exists, and $\omega^{-1}$ is again a primitive $N$-th root of unity. The powers of $\omega$ and of $\omega^{-1} = \omega^{N-1}$ take $O(N)$ multiplications. The three transforms take $O(N \log N)$ operations by the [FFT](fft-operation-count-over-a-field.md), the entrywise product $N$ multiplications, and the scaling $N$ more. By the [product formula](polynomial-product-from-dfts-over-a-field.md), entry $k < 2n - 1$ of the result is $c_k$. None of these counts depends on $F$ or $\omega$, so the total is at most $C' N \log_2 N$ for a constant $C'$, and since $N < 4n$ and $\log_2 N < \log_2 n + 2 \le 3 \log_2 n$ for $n \ge 2$, it is at most $C\, n \log_2 n$ with $C = 12 C'$. This is Sutherland's Corollary 3.31 for $R = F$, whose hypothesis $2 \in R^\times$ holds since $N \cdot 1_F \ne 0$ and $N$ is even. Over $\mathbb{C}$ the FFT procedure is stated in [FFT linear convolution returns the product polynomial (MIT/CLRS sign)](fft-polynomial-fft-linear-std-add-char-o.md), with its cost in [Cost bound for FFT linear convolution](fft-linear-time-le.md).

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture #3, "Finite field arithmetic", Massachusetts Institute of Technology, Fall 2023, [lecture notes](https://math.mit.edu/classes/18.783/2023/LectureNotes3.pdf) (PDF of 3 October 2023), §3.4.3, p. 12: Corollary 3.31 with its proof (for a commutative ring $R$ containing a primitive $n$-th root of unity, $n = 2^k$ and $2 \in R^\times$, two polynomials in $R[x]$ of degree less than $n/2$ are multiplied using $O(n \log n)$ operations in $R$).
- J. Erickson, *Algorithms*, lecture notes, Appendix A "Fast Fourier Transforms", version of 4 September 2022, [notes](https://jeffe.cs.illinois.edu/teaching/algorithms/notes/A-fft.pdf), §A.8 and Figure A.4 (the case $F = \mathbb{C}$: two polynomials given by $m$ and $n$ coefficients are multiplied in $\Theta((m + n)\log(m + n))$ arithmetic operations).
- V. Shoup, *A Computational Introduction to Number Theory and Algebra*, second edition, Cambridge University Press, 2009; read in the [author's version 2](https://shoup.net/ntb/ntb-v2.pdf): Exercises 17.21–17.23, which set the multiplication of polynomials with at most $\ell$ coefficients, using a primitive $2^n$-th root of unity with $2\ell \le 2^n < 4\ell$ and $O(\ell \operatorname{len}(\ell))$ operations in $R$, as exercises; cited beside the sources above.
