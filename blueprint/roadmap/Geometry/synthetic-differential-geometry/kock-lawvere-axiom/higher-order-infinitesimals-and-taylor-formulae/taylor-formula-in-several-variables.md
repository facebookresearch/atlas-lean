# Taylor's formula in several variables

Let $\mathcal E$ be cartesian closed with finite limits. Let $R$ be a commutative
$\mathbb Q$-algebra object satisfying Axiom $1'$, and let $f:U\to R$ with
$U\hookrightarrow R^n$ a subobject. Fix $k=(k_1,\ldots,k_n)\in\mathbb N^n$ and a point
$r\in U$ for which $r+d\in U$ for every $d\in D_{k_1}\times\cdots\times D_{k_n}$.
The containment means factorization through $U$, uniformly at each parameter object.

Then

$$
f(r+d)=\sum_{\alpha\leq k}\frac{d^\alpha}{\alpha!}\,\partial^\alpha f(r)
\qquad(d\in D_{k_1}\times\cdots\times D_{k_n}).
$$

Here $\alpha\leq k$ means $\alpha_i\leq k_i$ for every $i$,
$\alpha!=\prod_i\alpha_i!$, $d^\alpha=\prod_i d_i^{\alpha_i}$ and
$\partial^\alpha$ is the iterated coordinate partial derivative of total order
$|\alpha|=\sum_i\alpha_i$. The partial derivatives are evaluated on their natural domains;
commutation of mixed partials makes their order immaterial. Factorial denominators are units by
the $\mathbb Q$-algebra hypothesis. The statement holds for arbitrary generalized $r$ and
parameterized $f$, not only global points and functions.

The increment object here is the rectangular product of the $D_{k_i}$, rather than a
specified total-degree locus $D_m(n)$. No Axiom $1''$ hypothesis is required for this formula.

## Depends on

- [Axiom 1' for D_k](kock-lawvere-axiom-for-d-k.md)
- [Derivative and partial derivatives](../the-kock-lawvere-axiom/derivative.md)

## Proof depends on

- [Taylor's formula in one variable](taylor-formula-of-order-k.md)
- [Commutation of mixed partial derivatives](commutation-of-mixed-partial-derivatives.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.5, Theorem 5.2, equation (5.1), with the rectangular
  polynomial normal form of Proposition 5.1 and the standing Axiom $1'$ and $\mathbb Q$-algebra
  hypotheses; §I.4, Proposition 4.2, for mixed partials.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
