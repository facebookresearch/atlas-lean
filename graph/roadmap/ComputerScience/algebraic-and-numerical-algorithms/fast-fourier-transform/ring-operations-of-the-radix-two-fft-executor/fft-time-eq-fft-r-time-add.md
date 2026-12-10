# The charge of the FFT is its ring operations plus $5d \cdot 2^d$

Let $R$ be a
commutative ring. For every natural number $d$, every $\omega \in R$ and every vector
$x \in R^{2^d}$, the charge of the radix-two FFT of $x$ with root $\omega$ equals its number of
ring operations plus $5d \cdot 2^d$. In the cost model of the FFT this remainder is its array
element reads and writes: on each of the $d$ recursion levels, $2 \cdot 2^d$ in the even/odd
splits, $2^d$ in the zero output vectors and $2 \cdot 2^d$ in the butterflies.
