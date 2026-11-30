# Smooth algebra

Let $R$ be a commutative ring and $A$ a commutative $R$-algebra. Then $A$ is *smooth* over $R$ if
it is formally smooth ([`Algebra.FormallySmooth`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Basic.lean#L68 "Algebra.FormallySmooth")) and of finite presentation over $R$.

The cited source defines a smooth ring map as one of finite presentation whose naive cotangent
complex is quasi-isomorphic to a finite projective module in degree $0$, that is,
$H_1(L_{A/R}) = 0$ and $\Omega_{A/R}$ finite projective; for an algebra of finite
presentation this is the same condition. For a polynomial algebra $R[x_1, \ldots, x_n]$ the module $\Omega$ is free on
$d x_1, \ldots, d x_n$.

## Sources

- The Stacks Project, Section 10.137 (Smooth ring maps), Definition 10.137.1, <https://stacks.math.columbia.edu/tag/00T1>.
- The Stacks Project, Section 10.131 (Differentials), Lemma 10.131.14, <https://stacks.math.columbia.edu/tag/00RM>.
