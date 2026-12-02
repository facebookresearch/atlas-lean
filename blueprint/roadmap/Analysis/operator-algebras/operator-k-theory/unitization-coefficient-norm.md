# The unitization preserves the coefficient norm

Let $\mathbb k$ be a nontrivially normed field and $A$ a nonunital
normed ring and normed $\mathbb k$-space. Assume that scalar multiplication
commutes with multiplication on $A$, and that multiplication is a scalar
tower. Assume $A$ is a regular normed $\mathbb k$-algebra: its left
multiplication representation into bounded operators is isometric.

Equip $\operatorname{Unitization}(\mathbb k,A)$ with the canonical minimal
unitization norm. For every $a\in A$,

$$

 \|\iota_A(a)\|=\|a\|,\qquad \iota_A(a)=(0,a).

$$

The norm on $A$ is the specified original norm. This statement does not
assert an isometry of any separately chosen equivalent norm.

In particular, the formula applies to a possibly nonunital complex C-star
algebra with its given C-star norm.

## Sources

- Mathlib, [Unitization.norm_inr](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/Unitization.lean#L253-L254).
- Mathlib, [CStarRing.instRegularNormedAlgebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/Unitization.lean).
