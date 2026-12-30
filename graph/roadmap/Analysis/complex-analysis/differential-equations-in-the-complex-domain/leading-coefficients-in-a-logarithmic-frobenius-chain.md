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
- [Jordan chain of generalized eigenvectors ending at $b_\ell$](../../ordinary-differential-equations/one-parameter-groups-of-matrices/chain-of-generalized-eigenvectors.md)
- [Principal complex power $z^\alpha$](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/complex-powers-on-the-principal-branch/a-single-valued-power-for-complex-arguments.md)
- [Power of a complex variable with a matrix exponent](power-of-a-complex-variable-with-matrix-exponent.md)
- [Matrix of an endomorphism on a Jordan chain](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/to-matrix-eq-jordan-block.md)
- [Laurent expansion on an annulus](../cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md)
- [Residue of a function at a point](../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)
- [Eigenvector of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)

## Proof depends on

- [Preservation of rectangular intertwining relations by matrix exponentials](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md)
- [Exponential product law for commuting matrices](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md)
- [Exponential series through a prescribed degree with a factored remainder](../../ordinary-differential-equations/one-parameter-groups-of-matrices/exp-smul-eq-sum-add.md)
- [Derivative of the principal logarithm on the slit plane](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Derivative of the exponential curve $t\mapsto\exp(tM)$](../../ordinary-differential-equations/one-parameter-groups-of-matrices/derivative-of-the-exponential-curve-in-a-banach-algebra.md)
- [Local factorisation of the meromorphic vectors $u_s$ at their leading orders](../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/meromorphic-order-eq-int-iff.md)
- [Frobenius recurrence and the residue eigenvector](frobenius-recurrence-and-the-residue-eigenvector.md)

## Expansion

Attach the matrix power of a Jordan block in (4.91) and the logarithmic coefficient identities leading to (4.109), pp. 132, 135–136.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §4.3, (4.91), p. 132; §4.4, (4.96), (4.99)–(4.106) and the order comparison after (4.107), pp. 134–135; (4.109) and the two cases immediately below it, p. 136. The text normalizes $U(0)\ne0$; here a common power of $z$ may also be absorbed into the matrix exponent as in (4.94), p. 133.
