# Characteristic polynomial of a scalar companion matrix

**Lemma (Teschl, §3.3, (3.51)–(3.52), p. 74).** Let $n\ge 1$ be an integer, let $c_0,\ldots,c_{n-1}\in\mathbb C$, and put $P(z)=z^n+\sum_{j=0}^{n-1}c_jz^j$. Let $A$ be the companion matrix defined by $(Av)_i=v_{i+1}$ for $1\le i<n$ and $(Av)_n=-\sum_{j=0}^{n-1}c_jv_{j+1}$ for $v\in\mathbb C^n$. With $I$ the identity on $\mathbb C^n$, the characteristic polynomial $\det(zI-A)$ equals $P(z)$.

**Proof.** Expand the determinant of $zI-A$ along the last row. In the first $n-1$ rows, the only possibly nonzero entries are $z$ on the diagonal and $-1$ immediately above it. Deleting row $n$ and column $r$, for $1\le r\le n$, leaves a block with $r-1$ diagonal entries $z$ that is upper triangular, and a block with $n-r$ diagonal entries $-1$ that is lower triangular. The minor is therefore $z^{r-1}(-1)^{n-r}$, where an empty block contributes $1$. The cofactor sign $(-1)^{n+r}$ cancels the sign of the minor, leaving $z^{r-1}$. The last row contains $c_{r-1}$ in each column $r<n$ and $z+c_{n-1}$ in column $n$. Thus

$$\det(zI-A)=\sum_{r=1}^{n-1}c_{r-1}z^{r-1}+(z+c_{n-1})z^{n-1}=P(z).$$

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=86), AMS Graduate Studies in Mathematics 140, §3.3, the companion matrix and its last-row determinant expansion, (3.51)–(3.52), p. 74.
