# Exact ring-operation count of the radix-two FFT

Let $R$ be a commutative ring. For every
natural number $d$, every $\omega \in R$ and every vector $x \in R^{2^d}$, the radix-two FFT of
$x$ with root $\omega$ performs $C$ ring additions, subtractions and multiplications, where
$C + 1 = (2d + 1) \cdot 2^d$; that is, $C = (2d + 1) \cdot 2^d - 1$: the $2^d - 1$ squarings of
the root, and four operations in each of the $d \cdot 2^d / 2$ butterflies, the last twiddle
advance of each butterfly pass included. This is a count for this executor, not for every
FFT.
