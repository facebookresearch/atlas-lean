# The exact degree of a Hasse derivative when repeated addition is injective

Let $R$ be a unital semiring such that, for every positive integer $m$, the map $a\mapsto m\mathbin{\cdot}a$ on $R$ is injective. Here $m\mathbin{\cdot}a$ means the sum of $m$ copies of $a$; the hypothesis does not require division by $m$.

For $f\in R[X]$, let $d=\deg_{\mathbb N} f$, where the natural degree of the zero polynomial is zero. For every nonnegative integer $k$, the Hasse derivative $D_k f$ has natural degree

$$\deg_{\mathbb N}(D_k f)=\max(d-k,0).$$

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.natDegree_hasseDeriv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L199 "Polynomial.natDegree_hasseDeriv").
- The additive hypothesis is [injectivity of positive natural multiples](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L572-L573 "HasUniqueDiv").
