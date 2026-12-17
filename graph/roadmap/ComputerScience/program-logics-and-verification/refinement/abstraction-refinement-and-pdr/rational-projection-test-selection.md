# Model-guided test selection for rational projection

Let $T$ be the first-order theory of $\mathbb Q$ in the ordered linear-arithmetic language with rational constants and rational scalar multiplication. Let $\mathbf y$ be a finite tuple of distinct variables and $x$ a variable not in that tuple. Let $\phi(x,\mathbf y)$ be a quantifier-free formula in negation normal form with no other free variables. Assume each literal containing $x$ is a positive atom of the form $x=e$, $\ell<x$, or $x<u$, where $e$, $\ell$, and $u$ are affine terms in $\mathbf y$ with rational coefficients. Fix a strict total order on the syntactically distinct terms $e$, $\ell$, and $u$ that occur in these atoms.

The codomain is the disjoint union of three sets of formal tests: equality tests written $e$ for atoms $x=e$ occurring in $\phi$, right-infinitesimal tests written $\ell+\varepsilon$ for atoms $\ell<x$ occurring in $\phi$, and the singleton test $-\infty$. These are tags, not values assigned to $x$.

For every model $M$ of $T$ and valuation $\nu$ of $x$ and $\mathbf y$ satisfying $\phi$ in $M$, select a test as follows, evaluating atoms and comparing term values in $M$ under $\nu$:

1. If any equality atom $x=e$ occurring in $\phi$ is true, select the equality test for the least such term $e$ in the fixed syntactic order.
2. Otherwise, if any lower-bound atom $\ell<x$ occurring in $\phi$ is true, select $\ell+\varepsilon$ for a true lower-bound atom occurring in $\phi$ whose term has greatest value in $M$ under $\nu$. Among terms attaining that value, choose the least in the fixed syntactic order.
3. If neither case applies, select $-\infty$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Komuravelli, A. Gurfinkel, and S. Chaki, "SMT-based Model Checking for Recursive Programs", CAV (2014), arXiv:1405.4028v2, Section 5, p. 12, test-selection rule following equation (2).
