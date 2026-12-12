# Sylvester resultant with prescribed degrees

Let $K$ be a field and let $\ell,m\ge0$ be integers with $\ell+m\ge1$. For polynomials

$$P(x)=\sum_{j=0}^{\ell}a_jx^{\ell-j},\qquad Q(x)=\sum_{k=0}^{m}b_kx^{m-k}$$

in $K[x]$, with $a_0,\dots,a_\ell,b_0,\dots,b_m\in K$, the *resultant of $P$ and $Q$ with respect to $x$, with prescribed degrees $\ell$ and $m$*, is the determinant of order $\ell+m$

$$R_{\ell,m}(P,Q)=\det S_{\ell,m}(P,Q),$$

where the Sylvester matrix $S_{\ell,m}(P,Q)$ is the $(\ell+m)\times(\ell+m)$ matrix whose row $i$, for $1\le i\le m$, has $a_j$ in column $i+j$ for $0\le j\le\ell$, whose row $m+i$, for $1\le i\le\ell$, has $b_k$ in column $i+k$ for $0\le k\le m$, and whose other entries are $0$. The coefficients $a_0$ and $b_0$ may vanish: $\ell$ and $m$ bound the degrees of $P$ and $Q$, and the order of the determinant depends only on them. The resultant is a polynomial form in the coefficients $a_0,\dots,a_\ell,b_0,\dots,b_m$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, Appendix B.1, "Resultants", the Sylvester determinant (1) and the sentence after it, printed p. 739. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
