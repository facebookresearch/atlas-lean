# Zero-constant polynomials preserve finite-order infinitesimals

Let $\mathcal E$ have finite limits and let $R$ be a commutative ring object.
Fix external integers $r,n,m\geq0$ and a finite tuple of polynomials
$\phi_1,\ldots,\phi_m$ in $n$ variables whose constant coefficients are zero.
Coefficients may be morphisms $T\to R$ for a common parameter object $T$.
Their polynomial evaluation map $\phi:T\times R^n\to R^m$ restricts to

$$
T\times D_r(n)\longrightarrow D_r(m)\rightarrowtail R^m.
$$

Equivalently, every product of $r+1$ coordinates of $\phi(t,d)$ vanishes for
$d\in D_r(n)$. The factorization is unique because $D_r(m)$ is a subobject.
No KL axiom, field hypothesis or inverse of $2$ is used. For zero variables
or coordinates use the convention $D_r(0)=1$.

## Proof sketch

Every monomial of every $\phi_i$ has a variable factor. Expanding a product
of $r+1$ such polynomials gives terms each divisible by a product of $r+1$
input coordinates. Every such product vanishes on $D_r(n)$.

## Depends on

- [Coordinate neighbour relations and the empty-coordinate convention](coordinate-neighbour-relation.md)
- [Commutative ring object](../../../../CategoryTheory/monoidal-categories/commutative-ring-object.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, Proposition I.6.1 and its distributive-law
  proof. The same polynomial identities hold with parameterized coefficients;
  the empty-coordinate cases are the empty finite-product cases.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
