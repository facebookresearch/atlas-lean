# Polynomial moment exactness of the Lanczos compression

Let $T$ be a symmetric linear operator on a real inner product space and $r$ a unit vector.
Suppose the first $k$ Krylov vectors $r,Tr,\ldots,T^{k-1}r$ are linearly independent, with
$k=n+1$. For their Arnoldi compression $H$, the scalar moment $\langle r,p(T)r\rangle$
equals the first diagonal entry of $p(H)$ for every real polynomial of degree at most $2k-1$.
This is a scalar identity; the last power need not belong to the Krylov subspace.

## Sources

- T. Chen, *The Lanczos algorithm for matrix functions: a handbook for scientists*, arXiv:2410.11090v2, §7.1, Definition 7.1 and Corollary 7.3, pp. 51–52 (https://arxiv.org/pdf/2410.11090v2), for real symmetric matrices. The proof here uses only finitely many Krylov vectors and extends to arbitrary real inner product spaces.
