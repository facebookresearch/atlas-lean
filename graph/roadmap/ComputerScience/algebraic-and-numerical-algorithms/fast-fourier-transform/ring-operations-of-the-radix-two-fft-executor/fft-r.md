# Ring operations of the radix-two FFT

For a commutative ring $R$, a natural number $d$,
an element $\omega \in R$ and a vector $x \in R^{2^d}$, this is the radix-two FFT of $x$ with root
$\omega$, run by the same recursion as `fft` but charging only ring operations. For $d = 0$ it
returns $x$ at cost $0$. For $d + 1$ it takes the even- and odd-indexed subvectors
$e, o \in R^{2^d}$ that the FFT split returns (cost $0$), computes $\omega^2$ as
$\omega \cdot \omega$ (cost $1$), computes these transforms $q$ of $e$ and $r$ of $o$ with root
$\omega^2$, and returns the vector part of the result of the ring-operation butterfly pass with
$\omega$, $q$ and $r$ on the zero vector of length $2^{d+1}$ (cost $0$ for the zero vector). Its
time cost is the sum of the costs of all these steps.
