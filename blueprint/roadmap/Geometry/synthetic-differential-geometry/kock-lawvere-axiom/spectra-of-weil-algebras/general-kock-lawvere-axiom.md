# The general Kock–Lawvere axiom

Let $k$ be a commutative ring in $\mathbf{Set}$, let $\mathcal E$ be cartesian closed with
finite limits, and let $R$ be a commutative $k$-algebra object. For a Weil algebra
$W=k^N$ over $k$, form its scalar extension $R\otimes W$ and spectrum
$S_W=\operatorname{Spec}_R(W)$.

There is a specific canonical $R$-algebra morphism

$$
\alpha_W:R\otimes W\longrightarrow R^{S_W}.
$$

It is the exponential transpose of evaluation. If $e_0,\ldots,e_{N-1}$ is the specified
$k$-basis and $\rho_i:S_W\to R$ is evaluation on $e_i$, its formula is

$$
\alpha_W(t_0,\ldots,t_{N-1})(s)=\sum_{i=0}^{N-1}t_i\rho_i(s).
$$

Equivalently, in a presentation $W=k[X_1,\ldots,X_h]/J$ with polynomials $\phi_i$ representing
the basis elements, evaluation is $\sum_i t_i\phi_i(x)$ on $S_W\subseteq R^h$.

**Axiom $1^W_k$**, the general Kock–Lawvere axiom, says that this canonical $\alpha_W$ is an
$R$-algebra isomorphism for every Weil algebra over $k$. Thus every map $T\times S_W\to R$
has a unique such expansion with coefficients $T\to R$, uniformly in parameters. An arbitrary
isomorphism between the two objects is not the asserted axiom.

The case $W=k[\epsilon]$ is Axiom 1. Truncated polynomial Weil algebras give Axioms $1'$ and
$1''$. The definition assumes neither that $k$ is a field nor that $R$ is a
$\mathbb Q$-algebra. It does not assume the stronger comprehensive Axiom $2_k$.

## Depends on

- [Spectrum of a Weil algebra](spectrum-of-a-weil-algebra.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories-and-internal-homs/monoidal-closed-category.md)
- [The Kock–Lawvere axiom](../the-kock-lawvere-axiom/kock-lawvere-axiom.md)
- [Axiom 1' for D_k](../higher-order-infinitesimals-and-taylor-formulae/kock-lawvere-axiom-for-d-k.md)
- [Axiom 1'' for D_k(n)](../higher-order-infinitesimals-and-taylor-formulae/kock-lawvere-axiom-for-d-k-n.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.16, (16.4)–(16.5), Axiom $1^W_k$ following Theorem 16.1,
  and the paragraph following the axiom; Exercise 16.1 gives the total-degree Weil algebra.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
