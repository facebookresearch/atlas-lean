# Basepoint-zero maps preserve finite-order infinitesimals

Let $\mathcal E$ be cartesian closed with finite limits, and let $R$ be a
commutative ring object satisfying Axiom $1''$. For external integers
$r,n,m\geq0$, every parameter object $T$ and every map
$g:T\times D_r(n)\to R^m$ satisfying $g(t,0)=0$, there is a unique
factorization

$$
g:T\times D_r(n)\longrightarrow D_r(m)\rightarrowtail R^m.
$$

For $r,n\geq1$, it suffices to assume the single polynomial-expansion
isomorphism of Axiom $1''$ for this $D_r(n)$; the other instances are not
used. Cases $r=0$ or $n=0$ are the zero-singleton case; use $D_r(0)=1$.
No invertibility of $2$ or characteristic hypothesis is added.

## Proof sketch

The polynomial expansion of each coordinate of $g$ has constant coefficient
zero, by evaluation at $d=0$. Apply the zero-constant polynomial
preservation theorem to the resulting tuple, with its coefficients $T\to R$.

## Depends on

- [The Kock–Lawvere axiom for D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/kock-lawvere-axiom-for-d-k-n.md)
- [Coordinate neighbour relations and the empty-coordinate convention](coordinate-neighbour-relation.md)

## Proof depends on

- [Zero-constant polynomials preserve finite-order infinitesimals](polynomials-preserve-infinitesimals.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, Corollary I.6.2, following Axiom $1''$ and
  Proposition I.6.1. The proof uses only expansion on the source $D_r(n)$;
  categorical parameterization gives the displayed version at every $T$.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
