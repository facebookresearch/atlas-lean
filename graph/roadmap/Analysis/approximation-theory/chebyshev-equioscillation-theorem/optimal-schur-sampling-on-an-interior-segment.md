# Optimal Schur sampling on an interior segment

Let $0<a<b$ and $n\ge1$. An unknown holomorphic function $f$ on the right half-plane satisfies $|f|\le1$. Given at most $n$ exact complex point values there, we want its entire restriction to $[a,b]$, in the uniform norm. Points may be complex and chosen deterministically from earlier answers. The estimator need not be holomorphic or linear. A repeated reading gives only the same value, not a derivative.

Put $c=\sqrt{ab}$, $z=(w-c)/(w+c)$ and $r=(\sqrt b-\sqrt a)/(\sqrt b+\sqrt a)$. These coordinates take the half-plane to the unit disc and the target to $[-r,r]$. There is a unique ordered real tuple $-r<t_1<\cdots<t_n<r$ such that the normalized product

$$ B_{n,r}(z)=\prod_{j=1}^n\frac{z-t_j}{1-t_j z} $$

has the same maximum modulus on each of the $n+1$ gaps cut out by the zeros on $[-r,r]$. Write that common value as $E_n(r)$. The least possible worst-case recovery error, **even with adaptive queries**, is exactly $E_n(r)$. The unique optimal fixed design (up to order) consists of the points $w_j=c(1+t_j)/(1-t_j)$. The nodes are symmetric in the disc coordinates. The signed product takes alternating values of magnitude $E_n(r)$ at $n+1$ ordered points, including both endpoints.

**Composition and dyadic designs.** For all positive integers $m,n$,

$$B_{mn,r}=B_{m,E_n(r)}\circ B_{n,r},\qquad E_{mn}(r)=E_m(E_n(r)).$$

In particular $B_{1,r}(z)=z$, $E_1(r)=r$. Starting from these, put $v=E_n(r)$ and $u=v^2/(1+\sqrt{1-v^4})$. Then

$$E_{2n}(r)=u,\qquad B_{2n,r}(z)=\frac{B_{n,r}(z)^2-u}{1-u B_{n,r}(z)^2}.$$

The new $2n$ sampling nodes in disc coordinates are precisely the preimages of $\pm\sqrt u$ under $B_{n,r}$. Thus every power-of-two design can be recovered by scalar operations and real root finding.

## Depends on

- [Blaschke factors](../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md)

## Proof depends on

- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](../../complex-analysis/geometric-function-theory/schwarz-pick-lemma/schwarz-lemma.md)
- [Brouwer's fixed-point theorem for simplices with any finite vertex set](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point-of-finite.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Intermediate value theorem](../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Related topics

- [De la Vallée Poussin's theorem](de-la-vallee-poussin.md): polynomial alternation also certifies lower bounds.

## Expansion

- Projection of complex sample nodes onto the real segment in disc coordinates.
- Existence and uniqueness of nodes with alternating peaks of equal height.
- The Schur recursion and its value discs after interpolation.
- The matching lower bound along observations from an adaptive strategy.
- Composition of extremal Blaschke products and the doubling formula.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), §3.4, (3.89), printed p. 120, for the conformal map from the upper half-plane onto the unit disc; the disc coordinate $z=(w-c)/(w+c)$ is its rescaled and rotated form. The main result is derived here.
