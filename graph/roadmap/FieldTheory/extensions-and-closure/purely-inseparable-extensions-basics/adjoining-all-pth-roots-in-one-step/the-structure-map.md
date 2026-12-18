# The Frobenius structure map on a copy of the field

Let $k$ be a field and let $p$ be its exponential characteristic: $p$ is the characteristic when this is positive, and $p=1$ in characteristic zero. Take a copy $E$ of the field $k$, writing $[a]\in E$ for the copy of $a\in k$; addition and multiplication are those of $k$ in these coordinates.

The one-step root extension makes $E$ a $k$-algebra using the structure map

$$\iota:k\longrightarrow E,\qquad a\longmapsto[a^p].$$

Thus scalar multiplication is $a\cdot[b]=[a^p b]$. In characteristic zero this is the ordinary scalar action under the identification of the two fields.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [instAlgebraAdjoinPthRoots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/AdjoinPthRoots.lean#L39 "instAlgebraAdjoinPthRoots").
