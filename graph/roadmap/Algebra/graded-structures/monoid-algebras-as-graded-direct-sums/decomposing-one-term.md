# A single exponent contributes to just its labeled component

Let $R$ be a commutative semiring with identity, let $M,D$ be monoids written additively, and let $f:M\to D$ preserve addition and zero. Suppose equality in $D$ is decidable. In the monoid algebra $R[M]$, write $A_i$ for the submodule of finite sums supported on exponents $m$ with $f(m)=i$. Let $\delta:R[M]\to\bigoplus_i A_i$ take an element to its homogeneous components and $\iota_i:A_i\to\bigoplus_j A_j$ insert a summand. For all $a\in R$ and $m\in M$,

$$\delta(a[m])=\iota_{f(m)}(a[m]).$$

This is an equality of finitely supported families, also when $a=0$; the formula does not require $f$ to be injective.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AddMonoidAlgebra.GradesBy.decompose_single](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Grading.lean#L165 "AddMonoidAlgebra.GradesBy.decompose_single").
