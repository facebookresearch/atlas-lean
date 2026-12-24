# Sharp Riesz bounds for mixing an orthonormal basis with a rank-one phase

Let $(e_j)_{j\ge1}$ be an orthonormal basis in a complex Hilbert space $H$ and $v$ a unit vector. Use inner products linear in the second variable. For $|\lambda|=1$, let $U=I+(\lambda-1)v\langle v,\cdot\rangle$. For any subset $E\subseteq\{1,2,\dots\}$ use the vectors $f_j=Ue_j$ for $j\in E$ and $f_j=e_j$ for $j\notin E$. Put

$$
 p_E=\sum_{j\in E}|\langle e_j,v\rangle|^2,\qquad r_E=|\lambda-1|\sqrt{p_E(1-p_E)}.
$$

For every square-summable scalar sequence $c$ the series $\sum_j c_j f_j$ converges in norm, and one has the sharp bounds

$$
 (1-r_E)\|c\|_2^2\le\left\|\sum_j c_j f_j\right\|^2\le(1+r_E)\|c\|_2^2.
$$

The mixed family is a Riesz basis with respect to $(e_j)$ except precisely when $\lambda=-1$ and $p_E=1/2$. In that case its synthesis map $c\mapsto\sum_j c_j f_j$, from $\ell^2$ to $H$, has a one-dimensional kernel and a closed range of codimension one. Moreover, let $d=\inf_E |p_E-1/2|$. The optimal lower and upper squared bounds that hold simultaneously for all choices of $E$ are $1\mp|\lambda-1|\sqrt{1/4-d^2}$, respectively. The infimum defining $d$ is attained. In particular, if every choice gives a basis, the lower bound is uniformly positive over all choices.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Riesz basis of a Hilbert space](is-riesz-basis.md)
- [Synthesis operator of a square-summable family](synthesis-clm.md): the synthesis map in the statement is given by the same formula; that page's hypothesis $\sum_j\|f_j\|^2<\infty$ does not hold here, since every $f_j$ is a unit vector.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

A good expansion links:

- Expansion of a vector in an orthonormal basis and Parseval's relation (Teschl, §1.2, Theorem 1.3, (1.21)–(1.22), printed p. 47); no page yet.
- The rank-one phase $U=I+(\lambda-1)v\langle v,\cdot\rangle$ with $|\lambda|=1$ preserves norms; no page yet.
- The coordinate projection $x\mapsto\sum_{j\in E}\langle e_j,x\rangle e_j$ is an orthogonal projection: [Closed subspaces as ranges of orthogonal projections](../hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md).
- [Orthogonal projection onto the line of a unit vector](../hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md), for the operator $v\langle v,\cdot\rangle$.
- Inverse of a rank-one perturbation $I+\alpha v\langle w,\cdot\rangle$ of the identity when $1+\alpha\langle w,v\rangle\ne0$, and its kernel and range when $1+\alpha\langle w,v\rangle=0$; no page yet.
- The infimum of $|p_E-1/2|$ over all subsets $E$ is attained (the set of subset masses of a summable nonnegative sequence is closed); no page yet.
- [Synthesis operator of a square-summable family](synthesis-clm.md) and [Riesz basis of a Hilbert space](is-riesz-basis.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=59), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.2, Theorem 1.3, (1.21)–(1.22), printed p. 47, for the setting: orthonormal bases of a Hilbert space and the expansion of vectors in them.

The main result is derived here.
