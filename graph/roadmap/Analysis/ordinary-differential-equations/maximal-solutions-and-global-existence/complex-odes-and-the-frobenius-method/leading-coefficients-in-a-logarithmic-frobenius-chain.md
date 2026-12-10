# Leading coefficients in a logarithmic Frobenius chain

Suppose $A$ has a simple pole at $0$ with residue $A_0$. Write a fundamental matrix of $w'=A(z)w$ as $W(z)=U(z)z^M$ on the slit disc, with $U$ analytic at $0$ and $M$ constant. Take a Jordan chain $b_0,\ldots,b_\ell$ of $M$ for the eigenvalue $\mu$: $b_0\ne0$, $(M-\mu I)b_0=0$ and $(M-\mu I)b_s=b_{s-1}$ for $1\le s\le\ell$. Here $I$ is the identity matrix.

Let $m$ be the least index with nonzero Taylor coefficient in $U(z)b_0$. Put $\alpha=\mu+m$ and $u_s(z)=z^{-m}U(z)b_s$. Write $u_s(z)=\sum_{j\ge m_s}v_{s,j}z^j$ with $v_{s,m_s}\ne0$. On the principal branch the corresponding solutions are

$$
W(z)b_s=z^\alpha\sum_{k=0}^s\frac{(\log z)^k}{k!}\,u_{s-k}(z),\qquad 0\le s\le\ell.
$$

The leading indices satisfy $-m\le m_\ell\le\cdots\le m_0=0$, and $A_0v_{0,0}=\alpha v_{0,0}$. At each later index $1\le s\le\ell$, the leading coefficient obeys

$$
\big(A_0-(\alpha+m_s)I\big)v_{s,m_s}=
\begin{cases}
v_{s-1,m_{s-1}},&m_s=m_{s-1},\\
0,&m_s<m_{s-1}.
\end{cases}
$$

## Depends on

- [Analytic factor of a fundamental matrix at a simple singularity](analytic-factor-at-a-simple-singularity.md)
- [Power of a complex variable with a matrix exponent](power-of-a-complex-variable-with-matrix-exponent.md)
- [Matrix of an endomorphism on a Jordan chain](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/jordan-normal-form/to-matrix-eq-jordan-block.md)
- [Laurent expansion on an annulus](../../../complex-analysis/cauchy-theory/laurent-expansion.md)
- [Residue of a function at a point](../../../complex-analysis/cauchy-theory/residue-theorem/residue.md)
- [Eigenvector of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)

## Proof depends on

- [Frobenius recurrence and the residue eigenvector](frobenius-recurrence-and-the-residue-eigenvector.md)

## Expansion

Attach the matrix power of a Jordan block in (4.91) and the logarithmic coefficient identities leading to (4.109), pp. 132, 135–136.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS Graduate Studies in Mathematics 140, author-hosted version, §4.3, (4.91), p. 132; §4.4, (4.96), (4.99)–(4.106) and the order comparison after (4.107), pp. 134–135; (4.109) and its two cases, p. 136.
