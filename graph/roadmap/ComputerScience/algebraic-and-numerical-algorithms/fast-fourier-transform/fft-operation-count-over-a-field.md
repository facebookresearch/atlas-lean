# The radix-two FFT computes the DFT over a field with $O(N \log N)$ field operations

For $N = 2^k$, the radix-two fast Fourier transform computes the discrete Fourier transform of length $N$ at a primitive $N$-th root of unity in a field with $O(N \log N)$ operations in the field.

Let $F$ be a field and $N \ge 1$ an integer. A primitive $N$-th root of unity is an $\omega \in F$ with $\omega^N = 1$ and $\omega^m \ne 1$ for $0 < m < N$, and the discrete Fourier transform of $x \in F^N$ at $\omega$ has entries $\mathrm{DFT}_\omega(x)_j = \sum_{l=0}^{N-1} \omega^{jl} x_l$ for $0 \le j < N$; with $f = \sum_{l<N} x_l X^l$, this is $f(\omega^j)$. For $N = 2^k$, the *radix-two FFT* takes $x$ and the powers $\omega^0, \dots, \omega^{N-1}$. If $N = 1$ it returns $(x_0)$. Otherwise it writes $f = g + X^{N/2} h$ with $g$ and $h$ of degree less than $N/2$, forms $r = g + h$ and $s = \sum_{i < N/2} \omega^i (g_i - h_i) X^i$, that is, $s(X) = (g - h)(\omega X)$, recursively transforms $r$ and $s$ at the primitive $(N/2)$-th root of unity $\omega^2$, and returns $(r(\omega^0), s(\omega^0), r(\omega^2), s(\omega^2), \dots, r(\omega^{N-2}), s(\omega^{N-2}))$.

**Theorem.** Let $F$ be a field, $k \ge 1$ an integer, $N = 2^k$ and $\omega \in F$ a primitive $N$-th root of unity. The radix-two FFT outputs $\mathrm{DFT}_\omega(x)$ for every $x \in F^N$, and the number $T(N)$ of operations in $F$ that it uses satisfies $T(N) = 2T(N/2) + O(N)$, so that $T(N) = O(N \log N)$. The count $T(N)$ depends only on $N$, so the implied constants depend on neither $F$ nor $\omega$.

## Depends on

None.

## Proof depends on

None.

## Proof outline

Since $\omega^{N/2}$ squares to $1$ and differs from $1$, $\omega^{N/2} = -1$. For an even index $2i$, $f(\omega^{2i}) = g(\omega^{2i}) + h(\omega^{2i}) = r(\omega^{2i})$; for an odd index $2i + 1$, $f(\omega^{2i+1}) = \sum_{j < N/2} (g_j - h_j)\, \omega^j \omega^{2ij} = s(\omega^{2i})$. This is Sutherland's Theorem 3.30. Forming $r$ and $s$ takes $N/2$ additions, $N/2$ subtractions and $N/2$ multiplications, in every field and for every root, so $T(N) = 2T(N/2) + O(N)$, and unrolling the recursion over the $k$ levels gives $T(N) = O(N \log N)$. The same asymptotic upper bound holds for the decimation-in-time recursion of the [radix-two FFT](fft.md), whose [ring operations](ring-operations-of-the-radix-two-fft-executor/fft-r-time-le.md) are at most $3 \cdot 2^k \cdot k$ over every commutative ring.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture #3, "Finite field arithmetic", Massachusetts Institute of Technology, Fall 2023, [lecture notes](https://math.mit.edu/classes/18.783/2023/LectureNotes3.pdf) (PDF of 3 October 2023), §3.4.3, pp. 11–12: the algorithm "Fast Fourier Transform (FFT)" (p. 11) for a commutative ring containing a primitive $n$-th root of unity with $n = 2^k$, the operation count $T(n) = 2T(n/2) + O(n) = O(n \log n)$ in operations of the ring, a function of $n$ alone (p. 12), and Theorem 3.30 (the algorithm outputs $\mathrm{DFT}_\omega(f)$) with its proof (p. 12).
- J. Erickson, *Algorithms*, lecture notes, Appendix A "Fast Fourier Transforms", version of 4 September 2022, [notes](https://jeffe.cs.illinois.edu/teaching/algorithms/notes/A-fft.pdf), §§A.4–A.5 and Figure A.1 (the case $F = \mathbb{C}$, $\omega = e^{2\pi i/n}$, with running time $T(n) = 2T(n/2) + \Theta(n) = \Theta(n \log n)$, each arithmetic operation taking $O(1)$ time as footnote 1 assumes).
