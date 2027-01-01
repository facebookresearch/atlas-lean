# The Euclidean criterion for rational interpolation at distinct nodes

Let $a,b$ be nonnegative integers and put $\ell=a+b$. In a field $K$, prescribe values $y_0,\ldots,y_\ell$, not all zero, at pairwise distinct nodes $x_0,\ldots,x_\ell$. Set $f=\prod_{i=0}^\ell(X-x_i)$ and let $g$ be the unique polynomial of degree at most $\ell$ with $g(x_i)=y_i$ for all $i$.

A solution is a rational function represented by $A/B$ with $A,B\in K[X]$, $\deg A\le a$, $\deg B\le b$ and

$$
B(x_i)\ne0,\qquad A(x_i)=y_iB(x_i)\qquad(0\le i\le\ell).
$$

Start the extended Euclidean algorithm with triples $(r_0,s_0,t_0)=(f,1,0)$ and $(r_1,s_1,t_1)=(g,0,1)$. At step $i\ge1$ with $r_i\ne0$, let $q_i$ be the quotient of $r_{i-1}$ by $r_i$ and put

$$
(r_{i+1},s_{i+1},t_{i+1})=(r_{i-1},s_{i-1},t_{i-1})-q_i(r_i,s_i,t_i).
$$

Thus $r_i=s_if+t_ig$. Suppose a nonzero remainder of degree at most $a$ occurs, counting $g$ as the first remainder. Let $j$ be the first such index.

A solution exists if and only if $r_j$ and $t_j$ are relatively prime. In that case $\deg t_j\le b$ and $r_j/t_j$ is a solution.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [First barycentric formula](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/barycentric-interpolation/first-barycentric-formula.md), for the node polynomial and the Lagrange polynomial over a field.
- [The Euclidean algorithm for a pair of elements](../../../../../RingTheory/factorization-domains/euclidean-domains/euclidean-algorithm.md): use ordinary polynomial division without normalizing the remainders.

## Proof depends on

- `EuclideanDomain.div_add_mod`, `Polynomial.degree_mod_lt` and `Polynomial.degree_mul`
- [The factor theorem for a linear polynomial](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/factor-theorem.md)
- [Bézout’s identity for a greatest common divisor](../../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md) and `IsCoprime.dvd_of_dvd_mul_right`

## Sources

- Carlos D’Andrea, Teresa Krick and Agnes Szanto, [*Subresultants, Sylvester sums and the rational interpolation problem*, arXiv:1211.6895v3, 22 March 2014](https://arxiv.org/abs/1211.6895v3), identified on the record as the revision accepted by the *Journal of Symbolic Computation*. [§1, problem (1), p. 1](https://arxiv.org/pdf/1211.6895v3#page=1) and [§2, Theorem 2.3(1), p. 4](https://arxiv.org/pdf/1211.6895v3#page=4), restricted to simple nodes and a nonzero stopping remainder. The authors recall the criterion from von zur Gathen and Gerhard. [Journal edition, volume 68 (2015), pp. 72–83](https://doi.org/10.1016/j.jsc.2014.08.008) (not read; unverified).
- Mathlib, [`EuclideanDomain.div_add_mod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/EuclideanDomain/Defs.lean#L127-L128), [`Polynomial.degree_mod_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/FieldDivision.lean#L436-L439), [`Polynomial.degree_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Operations.lean#L675-L680), [`IsCoprime.dvd_of_dvd_mul_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Coprime/Basic.lean#L98-L102).
