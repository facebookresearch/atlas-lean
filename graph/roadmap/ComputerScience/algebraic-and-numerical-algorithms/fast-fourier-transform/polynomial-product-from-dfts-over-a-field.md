# The coefficients of a product are the inverse DFT of the product of the DFTs

Over a field with a primitive $N$-th root of unity $\omega$, two polynomials of degree less than $N/2$ are multiplied by evaluating both at the powers of $\omega$, multiplying the values, and inverting the discrete Fourier transform.

Let $F$ be a field, let $N \ge 1$ and $n \ge 1$ be integers with $2n \le N$, and let $\omega \in F$ be a primitive $N$-th root of unity: $\omega^N = 1$ and $\omega^m \ne 1$ for $0 < m < N$. Then $N \cdot 1_F \ne 0$ ([inversion of the discrete Fourier transform](dft-inversion-at-a-primitive-root-of-unity.md)).

**Theorem.** For all polynomials $f, g \in F[X]$ of degree less than $n$ (the zero polynomial included) and every $k$ with $0 \le k < N$, the coefficient of $X^k$ in $fg$ is

$$
[X^k]\,(fg) = N^{-1} \sum_{j=0}^{N-1} \omega^{-jk}\, f(\omega^j)\, g(\omega^j).
$$

Since $fg$ has degree at most $2n - 2 < N$, this determines $fg$. In terms of coefficient vectors padded with zeros to length $N$: the coefficient vector of $fg$ is $\mathrm{DFT}_\omega^{-1}\bigl(\mathrm{DFT}_\omega(f) \cdot \mathrm{DFT}_\omega(g)\bigr)$, where $\cdot$ is the entrywise product, $\mathrm{DFT}_\omega(f)_j = f(\omega^j)$, and $\mathrm{DFT}_\omega^{-1}(y)_k = N^{-1}\sum_{j<N} \omega^{-jk} y_j$ is the inverse transform of the [inversion page](dft-inversion-at-a-primitive-root-of-unity.md).

## Depends on

- [Inverting the discrete Fourier transform at a primitive root of unity in a field](dft-inversion-at-a-primitive-root-of-unity.md)

## Proof depends on

None.

## Proof outline

Write $fg = h + q\,(X^N - 1)$ with $\deg h < N$; since $\deg(fg) < N$, $q = 0$ and $h = fg$. As $\omega^{jN} = 1$, $(fg)(\omega^j) = f(\omega^j)\, g(\omega^j)$ for every $j$, which is Sutherland's Theorem 3.29, $\mathrm{DFT}_\omega(f * g) = \mathrm{DFT}_\omega(f) \cdot \mathrm{DFT}_\omega(g)$ for the cyclic convolution $f * g = fg \bmod (X^N - 1)$. Applying the inversion formula to the coefficient vector of $fg$ gives the theorem. Over $\mathbb{C}$, the case $n = 2^d$, $N = 2^{d+1}$, $\omega = e^{2\pi i/N}$ is stated for the FFT procedure in [FFT linear convolution gives the product coefficients (MIT/CLRS sign)](fft-linear-std-add-char-one-coeff.md).

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture #3, "Finite field arithmetic", Massachusetts Institute of Technology, Fall 2023, [lecture notes](https://math.mit.edu/classes/18.783/2023/LectureNotes3.pdf) (PDF of 3 October 2023), §3.4.3, p. 11: the cyclic convolution and the remark that $f * g = fg$ when $f$ and $g$ have degree less than $n/2$, Theorem 3.29 with its proof, and identity (1), $fg = f * g = \mathrm{DFT}_\omega^{-1}(\mathrm{DFT}_\omega(f) \cdot \mathrm{DFT}_\omega(g))$ for polynomials of degree less than $n/2$, $n$ being the transform length.
- J. Erickson, *Algorithms*, lecture notes, Appendix A "Fast Fourier Transforms", version of 4 September 2022, [notes](https://jeffe.cs.illinois.edu/teaching/algorithms/notes/A-fft.pdf), §A.8 (the case $F = \mathbb{C}$).
