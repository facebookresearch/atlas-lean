# Every vertex of a fully labelled cell has a bounded fixed-point residual

Let $T$ be a
continuous self-map of the standard $n$-simplex. Suppose points $z_v$ realize the vertices of an
$n$-simplex of Euclidean diameter at most $\varepsilon$. Each vertex has a label $i$ for which
$T_i(z_v)<(z_v)_i$, and all labels occur. Put $c=\varepsilon+\omega_T(\varepsilon)$ using the
Euclidean modulus. At every vertex the coordinate residuals $T_i(z_v)-(z_v)_i$ lie between
$-nc$ and $c$, and the Euclidean residual norm is at most $\sqrt{n(n+1)}\,c$.

## Sources

- A. R. Karlin and Y. Peres, *Game Theory, Alive*, [author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, §5.2, proof of Theorem 5.2.7 and Remark 5.2.8, pp. 104–105. At the vertex labelled zero the book gives coordinate bounds $-nc$ and $c$, and a norm bound $n(n+1)c$, for $c=\varepsilon+\omega(\varepsilon)$ and least-decreasing-coordinate labels. The quantified result for each vertex, unrestricted choice of decreasing label, and improved Euclidean bound $\sqrt{n(n+1)}c$ are proved here.
