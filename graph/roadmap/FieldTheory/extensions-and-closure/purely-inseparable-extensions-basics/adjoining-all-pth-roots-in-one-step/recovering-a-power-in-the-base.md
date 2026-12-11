# Every element has its $p$th power in the image of the base field

Let $k$ be a field, $p$ its exponential characteristic, and $E$ its one-step root extension. Write $\iota:k\to E$ for its structure map and $\rho:k\xrightarrow{\sim}E$ for the ring isomorphism sending an element to its copy. For every $y\in E$,

$$\iota\!\left(\rho^{-1}(y)\right)=y^p.$$

Here $\rho^{-1}(y)$ is an element of $k$, and the displayed equality holds in $E$. It is the inverse of the copy isomorphism that supplies the base element, not an inverse to Frobenius on $k$. In characteristic zero the exponent in this formula is one.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdjoinPthRoots.algebraMap_root_symm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/AdjoinPthRoots.lean#L55 "AdjoinPthRoots.algebraMap_root_symm").
