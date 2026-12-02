# The hypothesis matrix is symmetric

Let $X$ be a real $m \times k$ matrix and $C$ a real $r \times k$ matrix (a linear hypothesis $C\beta = c$ with $q = r$ restrictions), and let $B = (X^\top X)^{-1}X^\top$. The hypothesis matrix is $H_C = B^\top C^\top\big(C(X^\top X)^{-1}C^\top\big)^{-1}CB$ (matrix inverses, zero when singular). Then $H_C^\top = H_C$, for every $X$ and $C$; equivalently, $H_C$ is Hermitian, since the conjugate transpose of a real matrix is its transpose.
