# Inverting the discrete Fourier transform at a primitive root of unity in a field

Over a field, the discrete Fourier transform at a primitive $N$-th root of unity $\omega$ is inverted by the transform at $\omega^{-1}$ followed by division by $N$.

Let $F$ be a field, let $N \ge 1$ be an integer, and let $\omega \in F$ be a primitive $N$-th root of unity: $\omega^N = 1$ and $\omega^m \ne 1$ for $0 < m < N$. For $x = (x_0, \dots, x_{N-1}) \in F^N$, its *discrete Fourier transform* at $\omega$ is the vector $\mathrm{DFT}_\omega(x) \in F^N$ with entries

$$
\mathrm{DFT}_\omega(x)_j = \sum_{l=0}^{N-1} \omega^{jl} x_l \qquad (0 \le j < N),
$$

that is, the values $p(\omega^0), \dots, p(\omega^{N-1})$ of the polynomial $p = \sum_{l<N} x_l X^l$.

**Theorem.** The element $N \cdot 1_F$ is nonzero, so it has an inverse $N^{-1}$ in $F$, and for every $x \in F^N$ and every $k$ with $0 \le k < N$,

$$
x_k = N^{-1} \sum_{j=0}^{N-1} \omega^{-jk}\, \mathrm{DFT}_\omega(x)_j .
$$

Equivalently, $\mathrm{DFT}_\omega$ is a bijection of $F^N$ whose inverse is $x \mapsto N^{-1}\, \mathrm{DFT}_{\omega^{-1}}(x)$.

## Depends on

None.

## Proof depends on

None.

## Proof outline

For $j \ne k$ in $\{0, \dots, N - 1\}$, the element $\omega^{j-k}$ is an $N$-th root of unity different from $1$, so $\sum_{l<N} \omega^{(j-k)l} = 0$; for $j = k$ the sum is $N$. So the matrix $(\omega^{-jl})_{j,l}$ times the matrix $(\omega^{jl})_{j,l}$ is $N$ times the identity. Over $\mathbb{C}$ with $\omega = e^{2\pi i/N}$, where $\omega^{-1} = \overline{\omega}$, this is Erickson's Lemma A.1; [Fourier matrix times its inverse is the identity](../../../LinearAlgebra/special-matrices/circulant-matrices/the-fourier-matrix/fourier-matrix-mul-inv.md) states the case $\omega = e^{2\pi i/N}$ over $\mathbb{C}$, with the two factors in the other order and the factor $1/N$ in the second.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture #3, "Finite field arithmetic", Massachusetts Institute of Technology, Fall 2023, [lecture notes](https://math.mit.edu/classes/18.783/2023/LectureNotes3.pdf) (PDF of 3 October 2023), §3.4.3, p. 10: the definition of $\mathrm{DFT}_\omega$ for a commutative ring containing a primitive $n$-th root of unity (which for a field is a primitive root of unity in the usual sense), and the statement that the Vandermonde matrix $V_\omega$ is invertible with inverse $\frac1n V_{\omega^{-1}}$, so that $\mathrm{DFT}_\omega^{-1} = \frac1n \mathrm{DFT}_{\omega^{-1}}$.
- Mathlib, `IsPrimitiveRoot.neZero'` in `Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean` at commit [fc4f59e](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean): in an integral domain with a primitive $N$-th root of unity, $N \ge 1$, the element $N \cdot 1$ is nonzero.
- J. Erickson, *Algorithms*, lecture notes, Appendix A "Fast Fourier Transforms", version of 4 September 2022, [notes](https://jeffe.cs.illinois.edu/teaching/algorithms/notes/A-fft.pdf), §A.7, Lemma A.1 (the case $F = \mathbb{C}$, $\omega = e^{2\pi i/n}$).
