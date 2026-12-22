# Operator norm bound for multilinear maps

Let $K$ be a nontrivially normed field and $T$ a continuous multilinear map from a finite family of seminormed $K$-spaces to another such space. For every input tuple $(x_i)$, $‖T((x_i))‖≤‖T‖∏_i‖x_i‖$. The product runs over the finite index set of the input family, with empty product $1$. Here $\|T\|$ is the multilinear operator norm and $\|x_i\|$ the seminorm in factor $i$.

## Idea

Each argument contributes one factor because of linearity in each slot. The operator norm supplies the common coefficient for all tuples.

## Statements

- [Bounding the value by the product of input norms](bounding-the-value-by-the-product-of-input-norms.md) (`ContinuousMultilinearMap.le_opNorm`)

## In Mathlib

- [The same estimate for a continuous alternating map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Alternating/Basic.lean#L218 "ContinuousAlternatingMap.le_opNorm") (`Analysis/Normed/Module/Alternating/Basic`)
