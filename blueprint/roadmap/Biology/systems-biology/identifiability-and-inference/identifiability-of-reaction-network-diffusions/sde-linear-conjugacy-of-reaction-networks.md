# SDE linear conjugacy of reaction networks

This page asks when two reaction networks on the same species admit rate constants for which a linear change of coordinates carries the stopped solutions of one diffusion approximation onto those of the other. It answers the question in terms of scaled cones at each source complex.

**Setting.** A reaction network $\mathcal{N} = (\mathcal{S}, \mathcal{C}, \mathcal{R})$ has species $\mathcal{S}=\{S_1,\dots,S_n\}$, complexes $\mathcal{C}$ (nonnegative integer combinations of species, written as vectors in $\mathbb{Z}^n_{\ge 0}$) and reactions $y\to y'\in\mathcal{R}$. Each reaction consumes its *source complex* $y$ and produces its product complex $y'$. With mass-action rate constants $\kappa=(\kappa_{y\to y'})>0$, the network has diffusion approximation (chemical Langevin SDE)

$$dX_t = \sum_{y\to y'\in\mathcal{R}} \kappa_{y\to y'}X_t^{y}(y'-y)\,dt + \Bigl(\sum_{y\to y'}\kappa_{y\to y'}X_t^{y}(y'-y)(y'-y)^{\top}\Bigr)^{1/2} dW_t ,$$

where $X_t\in\mathbb{R}^n_{>0}$ is the vector of species abundances, $X_t^{y}=\prod_{i=1}^n X_{t,i}^{y_i}$, $W$ is an $n$-dimensional Brownian motion and the square root is the positive semidefinite one. Here $(y'-y)(y'-y)^{\top}$ is the $n\times n$ product of the column vector $y'-y$ with its transpose. A *stopped solution* is the solution started at $x$ in a bounded open set $U\subseteq\mathbb{R}^n_{>0}$ and stopped on leaving $U$. Such a solution is unique, so its law is determined by the drift and diffusion matrix. A second network $\mathcal{N}'=(\mathcal{S},\mathcal{C}',\mathcal{R}')$ on the same species carries rate constants $\kappa'>0$. For a source complex $y$, the open cone

$$\operatorname{Cone}_{\mathcal{R}}(y) = \Bigl\{\sum_{y\to y'\in\mathcal{R}}\alpha_{y\to y'}\bigl(y'-y,(y'-y)(y'-y)^{\top}\bigr) : \alpha > 0\Bigr\}$$

is the set of positive combinations, with one coefficient $\alpha_{y\to y'}>0$ for each reaction of $\mathcal{R}$ with source $y$. An $n\times n$ permutation matrix $P$ reorders the species, and $P^{\top}=P^{-1}$ applied to a complex $y$ gives the complex $P^{\top}y$ with its species reindexed back. For an $n\times n$ matrix $G$ and a complex $w$, the scaled cone of $\mathcal{R}'$ at $w$ is

$$\operatorname{Cone}^G_{\mathcal R'}(w)=\Bigl\{\sum_{w\to w'\in\mathcal R'}\alpha_{w\to w'}\bigl(G(w'-w),\,G(w'-w)(w'-w)^{\top}G^{\top}\bigr):\alpha>0\Bigr\},$$

with one coefficient for each reaction of $\mathcal{R}'$ with source $w$.

**Theorem.** Let $\mathcal N$ and $\mathcal N'$ share species, with $\mathcal R\ne\mathcal R'$. There are rate constants for which $(\mathcal N,\kappa)$ and $(\mathcal N',\kappa')$ are linearly conjugate with respect to their SDEs iff a condition holds. Linear conjugacy means that a linear bijection $h$ of $\mathbb R^n_{>0}$ carries the stopped solutions of one network to those of the other, started at $h(x)$: for every bounded open $U\subseteq\mathbb R^n_{>0}$ and $x\in U$, $h$ applied to the solution of $(\mathcal N,\kappa)$ started at $x$ and stopped on leaving $U$ has the law of the solution of $(\mathcal N',\kappa')$ started at $h(x)$ and stopped on leaving $h(U)$. The condition is that there is $G = DP$, with $D$ a positive diagonal $n\times n$ matrix and $P$ an $n\times n$ permutation matrix, such that the source complexes of $\mathcal N'$ are exactly the complexes $P^{\top}y$ with $y$ a source complex of $\mathcal N$ and, for every source complex $y$ of $\mathcal N$,

$$\operatorname{Cone}_{\mathcal R}(y)\cap\operatorname{Cone}^G_{\mathcal R'}(P^{\top}y)\ne\emptyset.$$

## Expansion

Take $h(x)=G^{-1}x$. The image $h(X)$ of a stopped solution of $(\mathcal N,\kappa)$ solves the martingale problem with drift $G^{-1}A(Gz)$ and diffusion matrix $G^{-1}B(Gz)G^{-\top}$, where $A$ and $B$ are the drift and diffusion matrix of $(\mathcal N,\kappa)$. So $h(X)$ has the law of the stopped solution of $(\mathcal N',\kappa')$ iff $A(x)=GA'(G^{-1}x)$ and $B(x)=GB'(G^{-1}x)G^{\top}$ for all $x$. Since $(G^{-1}x)^{w}$ is a positive multiple of $x^{Pw}$, the monomial of a source $w$ of $\mathcal N'$ becomes $x^{Pw}$. Comparing coefficients monomial by monomial, with the positive multiples absorbed into the rates, gives the matching of source complexes and the cone condition at each source; the rates at different sources can be chosen independently.

Theorem 3.7 as printed asks that $\mathcal N$ and $\mathcal N'$ have the same complexes up to the permutation $P$, and compares $\operatorname{Cone}_{\mathcal R}(y)$ with the scaled cone of the reactions of $\mathcal N'$ with the same source $y$. Equality of all complexes is not necessary. The source's one-species example of confoundable networks $S\leftarrow\emptyset\to4S$, $S\to\emptyset$ and $2S\leftarrow\emptyset\to3S$, $S\to\emptyset$ gives both the drift $9-s$ and the diffusion matrix $s+21$, so the identity map conjugates them, although their complex sets $\{0,S,4S\}$ and $\{0,S,2S,3S\}$ have different sizes. Only the source complexes enter the drift and diffusion. A permutation of species moves a source $y$ of $\mathcal N$ to $P^{\top}y$ on the side of $\mathcal N'$, which is the indexing used above.

Uniqueness of the law itself follows from strong existence and uniqueness up to the exit time of bounded open sets of the positive orthant and the martingale problem for the generator.

## Sources

- L. Faul, L. Hoessly, P. Xia, "Identifiability of SDEs for reaction networks", *European Journal of Applied Mathematics* 37(6) (2026), 1487–1505, Theorem 3.7 and its proof in Section 7, <https://doi.org/10.1017/s0956792526100382> (preprint arXiv:2505.07638).
