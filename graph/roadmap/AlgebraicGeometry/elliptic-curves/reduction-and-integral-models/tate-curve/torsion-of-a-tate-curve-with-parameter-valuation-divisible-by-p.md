# The p-torsion of a Tate curve whose parameter has valuation divisible by p

Let $K$ be a finite extension of $\mathbb Q_\ell$, with the ring of integers $\mathcal O$, the normalized valuation $v$, an algebraic closure $\overline K$ and the absolute Galois group $G_K$. Let $q\in K^\times$ with $v(q)>0$, and let $\psi\colon G_K\to\{\pm1\}$ be an unramified character. Let $p$ be a prime number that divides $v(q)$, and let

$$
V=\bigl\{z\in\overline K^\times:\ z^p\in q^{\mathbb Z}\bigr\}/q^{\mathbb Z}
$$

be the group of the elements of order dividing $p$ in $\overline K^\times/q^{\mathbb Z}$, with the action $\sigma\cdot z=\sigma(z)^{\psi(\sigma)}$ of $G_K$.

1. If $p\ne\ell$, then $V$ is unramified: the inertia group of $K$ acts trivially on it.
2. If $p=\ell$, then there is a commutative finite flat group scheme $\mathcal G$ over $\mathcal O$ of order $p^2$, annihilated by $p$, with $\mathcal G(\overline K)\cong V$ as $G_K$-modules.

By Tate's theorem, as cited below, if an elliptic curve $E$ over $K$ has multiplicative reduction and the valuation of its minimal discriminant is divisible by $p$, then the group $E[p]$ is such a $V$. Here $v(q)$ is the valuation of the minimal discriminant, and $\psi$ is trivial if and only if the reduction is split.

## Depends on

- [Finite locally free group schemes and Cartier duality](../../../abelian-varieties/deformations-and-p-divisible-groups/finite-locally-free-group-schemes-and-cartier-duality.md)

## Proof depends on

- [The finite group scheme of n-th roots of the powers of a unit](../../../group-schemes/finite-locally-free/group-scheme-of-roots-of-powers-of-a-unit.md), for the case that $\psi$ is trivial and for the points in assertion 1
- [Twisting a finite locally free group scheme by an unramified quadratic character](../../../group-schemes/finite-locally-free/twist-by-an-unramified-quadratic-character.md), for the general case
- [Tate's uniformization of an elliptic curve with multiplicative reduction](tate-uniformization-for-multiplicative-reduction.md), for the last paragraph

## Expansion

First compare the statement with the discussion of representations that are finite at $p$ in J.-P. Serre, *Sur les représentations modulaires de degré 2 de Gal(Q̄/Q)*, Duke Mathematical Journal 54 (1987) (not read; unverified); the place is to be found. Tate's theorem over $p$-adic fields, the finite flat group scheme for the case that $\psi$ is trivial, and its twist by $\psi$ have pages of their own, listed under Proof depends on.

## Sources

- J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in Mathematics 151, Springer, 1994, Chapter V, Theorems 3.1 and 5.3 (not read; unverified), for Tate's theorem.
- The two assertions in this form and their proof are derived here.
