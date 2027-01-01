# Common roots and vanishing resultants

Let $K$ be a field with algebraic closure $\overline K$, let $\ell,m\ge0$ be integers with $\ell+m\ge1$, and let $P(x)=\sum_{j=0}^{\ell}a_jx^{\ell-j}$ and $Q(x)=\sum_{k=0}^{m}b_kx^{m-k}$ be polynomials in $K[x]$, where $a_0$ and $b_0$ may vanish. Their resultant $R(P,Q,x)$ with respect to $x$ is the Sylvester determinant of order $\ell+m$ whose row $i$, for $1\le i\le m$, has $a_j$ in column $i+j$ for $0\le j\le\ell$, whose row $m+i$, for $1\le i\le\ell$, has $b_k$ in column $i+k$ for $0\le k\le m$, and whose other entries are $0$.

1. If $P$ and $Q$ have a common root in $\overline K$, then $R(P,Q,x)=0$.
2. If $R(P,Q,x)=0$, then $a_0=b_0=0$, or $P$ and $Q$ have a common root in $\overline K$.

A polynomial whose coefficients all vanish has every element of $\overline K$ as a root.

## Depends on

- [Every field has an algebraic closure](../../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)

## Proof depends on

- [Zero determinant and nonzero solutions of a homogeneous system](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md)

## Remarks

The source's claims beyond the statement above. With prescribed degrees, two vanishing leading coefficients can make the determinant zero without a common finite root. For example, for $tx-2$ and $tx^2-4$ over $\mathbb Q$, with $t\in\mathbb Q$, the determinant with prescribed degrees $1$ and $2$ is $4t(1-t)$. At $t=1$ the common root is $2$; at $t=0$ both become nonzero constants (Flajolet and Sedgewick, Appendix B.1, printed p. 740).

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, Appendix B.1, "Resultants", the Sylvester determinant (1), properties (i) and (ii) and the sketch of the proof of (i), printed pp. 739–740. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
