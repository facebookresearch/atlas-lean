# Pythagoras identity for nested Galerkin solutions

For a symmetric coercive problem, the squared energy error of a Galerkin solution on a larger subspace is smaller by exactly the squared energy distance between the two Galerkin solutions.

Let $V$ be a real Hilbert space, $B$ a symmetric, coercive and bounded bilinear form on $V$ with energy norm $\|v\|_B := B(v, v)^{1/2}$, and $L \in V^*$, and let $u \in V$ be the [variational solution](../../c-a-s-lemma/variational-solution.md): $B(u, v) = L(v)$ for all $v \in V$. Let $W \subseteq W_* \subseteq V$ be finite-dimensional linear subspaces with [Galerkin solutions](../../c-a-s-lemma/galerkin-solution.md) $U \in W$ and $U_* \in W_*$. Then

$$
\|u - U\|_B^2 = \|u - U_*\|_B^2 + \|U_* - U\|_B^2 .
$$

The identity holds trivially when $W = W_*$, since then $U = U_*$.

## Depends on

- [Solution of a coercive variational problem](../../c-a-s-lemma/variational-solution.md)
- [Galerkin solution](../../c-a-s-lemma/galerkin-solution.md)

## Proof depends on

- [Galerkin orthogonality](../../c-a-s-lemma/galerkin-orthogonality.md)

## Sources

- [J. M. Cascon, C. Kreuzer, R. H. Nochetto, and K. G. Siebert, Quasi-optimal convergence rate for an adaptive finite element method, *SIAM J. Numer. Anal.* 46 (2008), 2524–2550](https://doi.org/10.1137/07069047X), §2.3, equation (2.4), for nested finite element spaces.
- C. Carstensen, M. Feischl, M. Page, and D. Praetorius, Axioms of adaptivity, *Comput. Math. Appl.* 67 (2014), 1195–1253, <https://doi.org/10.1016/j.camwa.2013.12.003> (not read; unverified); arXiv version [arXiv:1312.1171v1](https://arxiv.org/abs/1312.1171v1), §3.6, equations (3.13) and (3.14), p. 16, for nested discrete subspaces of a Hilbert space whose bilinear form is a scalar product.
