# Bochner–Kodaira–Nakano identity and a priori estimate

Let $(X,\omega)$ be a Kähler manifold of complex dimension $n$ and $(F,h)$ a holomorphic
vector bundle with a smooth Hermitian metric. Let $D',D''$ be the two parts of its Chern
connection and $D'^*,D''^*$ their formal adjoints. On smooth $F$-valued $(p,q)$-forms,
$0\le p,q\le n$, put

$$\Delta'=D'D'^*+D'^*D',\qquad \Delta''=D''D''^*+D''^*D''.$$

Write $B$ for exterior multiplication by $i\Theta_{F,h}$, acting on the bundle coefficients
by the curvature endomorphisms, and $\Lambda_\omega$ for the adjoint of exterior multiplication
by $\omega$. The Bochner–Kodaira–Nakano identity is

$$\Delta''=\Delta'+A,\qquad A=B\Lambda_\omega-\Lambda_\omega B.$$

If $X$ is compact, every smooth $F$-valued $(p,q)$-form $u$ satisfies

$$\|D''u\|_2^2+\|D''^*u\|_2^2\ \ge\ \int_X\langle Au,u\rangle_{\omega,h}\,dV_\omega.$$

Here $\|v\|_2^2=\int_X |v|_{\omega,h}^2\,dV_\omega$ and $dV_\omega=\omega^n/n!$.
This compact case needs no sign condition on $A$.

## Remarks

The source's claims beyond the statement above.

In the proof of (5.1) (pp. 31–32), Demailly uses the same estimate on a Kähler manifold with
complete geodesic distance, for $q\ge 1$ and $A$ positive definite in bidegree $(p,q)$. It holds
for smooth compactly supported forms and for all $u$ with $u,D''u,D''^*u$ in $L^2$, the
derivatives taken in the sense of distributions.

## Depends on

- [Kähler identities for bundle-valued forms](bundle-valued-kahler-identities.md), for the Chern
  connection, curvature, Lefschetz operators and formal adjoints
- [Hermitian Laplacians and the Dolbeault Hodge theorem](../../hodge-theory/kahler-hodge-theory/hermitian-laplacians-and-dolbeault-hodge-theorem.md),
  for the sign convention for the two Laplacians

## Proof depends on

The algebraic input is the graded Jacobi identity for operators on forms (Demailly, §4, p. 28).

- [Kähler identities for bundle-valued forms](bundle-valued-kahler-identities.md), for the
  commutators in (4.5) and the curvature action $D'D''+D''D'$

## Sources

- J.-P. Demailly, *L² Vanishing Theorems for Positive Line Bundles and Adjunction Theory*,
  CIME lectures, Cetraro, 1994, [arXiv:alg-geom/9410022v3](https://arxiv.org/abs/alg-geom/9410022v3)
  (28 February 1995), §4, the Laplacians and formal adjoints on pp. 26–27, the graded Jacobi
  identity and (4.5) on p. 28, (4.6)–(4.7) on pp. 28–29; §5, proof of (5.1), pp. 31–32.
