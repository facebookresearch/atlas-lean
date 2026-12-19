# Orthogonal finite-dimensional lifts of amenable subalgebras

**Theorem (Ma–Wu–Ye, Theorem 1.1, p. 2).** Let $(M,\tau)$ be a type II$_1$ factor and $\omega$ a free ultrafilter on $\mathbb N$. Let $A,B\subseteq M^\omega$ be amenable von Neumann subalgebras with separable predual, orthogonal for the ultrapower trace $\tau_\omega$. Then there are finite-dimensional von Neumann subalgebras $A_n,B_n\subseteq M$ with $A_n\perp_\tau B_n$ for every $n\ge 1$ and

$$
A\subseteq\prod_\omega A_n,\qquad B\subseteq\prod_\omega B_n.
$$

These products are tracial ultraproducts inside $M^\omega$. If $A$ is abelian, the $A_n$ may be chosen abelian; if $B$ is abelian, the $B_n$ may be chosen abelian.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)
- [Finite-order independence and lifting unitaries](../independence-and-lifting-conventions.md)

## Proof depends on

- [Orthogonal lifts of finite-dimensional subalgebras](orthogonal-lifts-of-finite-dimensional-subalgebras.md)

## Proof

Choose increasing finite-dimensional approximants to $A$ and $B$ with weakly dense unions. Choose sequences from those unions that are $2$-norm dense in the respective unit balls, and arrange that the $k$th approximants contain the first $k$ terms of both sequences. At each stage $k$, Proposition 3.4 gives orthogonal coordinate embeddings of the two approximants. Fix contraction representatives of the dense sequences. Let $F_k$ be the set of coordinates where the stage-$k$ embeddings match those representatives for the first $k$ terms on both sides within $1/k$ in $2$-norm. Every $F_k$ belongs to $\omega$.

Set $E_k=\{n:n\ge k\}\cap\bigcap_{j=1}^k F_j$. At coordinate $n$, use the images of the approximants at the largest stage $k$ for which $n\in E_k$, taking stage $1$ if there is none. The stages tend to infinity along $\omega$. The resulting coordinate algebras are orthogonal at every coordinate, and the error bound on $E_k$ puts each member of each dense sequence in its respective ultraproduct. The $2$-norm closedness of the ultraproduct unit balls gives the two inclusions. On either abelian side the approximants, and hence their images, are abelian (proof of Theorem 1.1, pp. 11–13).

## Sources

- M. Ma, W. Wu and Y. Ye, [Orthogonal lifting and amenability in ultrapowers](https://arxiv.org/abs/2611.29924v1), Theorem 1.1, p. 2; proof in §3, pp. 11–13.
