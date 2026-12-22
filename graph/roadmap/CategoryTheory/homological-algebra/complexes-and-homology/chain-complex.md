# Chain complexes

Let $\mathcal C$ be a category with zero morphisms and $I$ an additive right-cancellative semigroup with a distinguished element $1$. An $I$-indexed *chain complex* in $\mathcal C$ consists of objects $C_i$ for $i\in I$ and morphisms $d_{ij}:C_i\to C_j$ for $i,j\in I$ such that

- $d_{ij}=0$ unless $j+1=i$;
- $d_{jk}\circ d_{ij}=0$ for all $i,j,k\in I$.

For modules over a ring $R$ with identity, indexed by $\mathbb Z$, the differentials are $R$-linear maps $\partial_n:C_n\to C_{n-1}$ with $\partial_n\circ\partial_{n+1}=0$. For indexing by $\mathbb N$ instead, these maps start at $n=1$ and every differential out of $C_0$ is zero. Taking $R=\mathbb Z$ gives chain complexes of abelian groups.

## Sources

- Mathlib, [`ChainComplex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologicalComplex.lean#L151), [`HomologicalComplex` and `d_comp_d`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologicalComplex.lean#L59-L77) and the [downward shape](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ComplexShape.lean#L172-L187).
- Mathlib, [the category of modules](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Basic.lean#L51-L105) and [integer modules as abelian groups](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Grp/ZModuleEquivalence.lean#L33-L55).
