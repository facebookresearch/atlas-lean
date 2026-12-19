# Extending an intermediate-field embedding when minimal polynomials split

Let $E/F$ and $K/F$ be field extensions. Suppose that every $x\in E$ is integral over $F$ and that its minimal polynomial over $F$ splits in $K[X]$ after mapping the coefficients into $K$. Let $L$ be any intermediate field of $E/F$. Every $F$-algebra embedding $f:L\to K$ extends to an $F$-algebra embedding $\varphi:E\to K$: for every $y\in L$, $\varphi(y)=f(y)$. No finiteness or separability hypothesis is required.

Source: Mathlib, [IntermediateField.exists_algHom_of_splits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Extension.lean#L341 "IntermediateField.exists_algHom_of_splits").
