# The Gelfand star isomorphism

For a commutative unital complex C⋆-algebra $A$, the Gelfand star transform is the complex star algebra equivalence from $A$ to the algebra of continuous complex-valued functions on its character space. It sends $a$ to the function $χ↦χ(a)$; the algebra operations and involution on the function side are pointwise. A character $\chi:A\to\mathbb C$ is a nonzero continuous multiplicative complex-linear functional; the character space carries the topology of pointwise convergence.

## Idea

Characters turn multiplication into ordinary scalar multiplication. Surjectivity says that every continuous function on the character space can be obtained by evaluating one element of the algebra.

## Statements

- [Evaluation on characters as an isomorphism of commutative C⋆-algebras](evaluation-on-characters-as-an-isomorphism-of-co.md) (`gelfandStarTransform`)

## In Mathlib

- [The commutative C⋆-algebra of continuous functions on a compact space with values in a commutative C⋆-algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/ContinuousMap.lean#L47 "ContinuousMap.instCommCStarAlgebra") (`Mathlib/Analysis/CStarAlgebra/ContinuousMap`)
- [The commutative C⋆-algebra of bounded families of elements in nontrivial commutative C⋆-algebras](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/lpSpace.lean#L35 "instCommCStarAlgebraSubtypePreLpMemAddSubgroupLpTopENNRealOfNontrivial") (`Mathlib/Analysis/CStarAlgebra/lpSpace`)
