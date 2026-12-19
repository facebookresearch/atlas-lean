# Exactness survives restriction of scalars

Let $f:R\to S$ be a unital ring homomorphism and $A\xrightarrow{u}B\xrightarrow{v}C$ a short complex of left $S$-modules in one universe, meaning $vu=0$. If the complex is exact at $B$ (the image of $u$ equals the kernel of $v$), the complex obtained by restricting scalars along $f$ is exact there as a complex of $R$-modules. There is no injectivity condition at $A$ or surjectivity condition at $C$.

Source: Mathlib, [`ModuleCat.restrictScalars_map_exact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/ChangeOfRingsExact.lean#L33 "ModuleCat.restrictScalars_map_exact").
