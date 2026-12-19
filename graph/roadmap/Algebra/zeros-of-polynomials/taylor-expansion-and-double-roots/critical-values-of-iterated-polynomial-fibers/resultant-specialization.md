# Coefficient maps preserve the resultant

Let $\varphi:R\to S$ be a homomorphism of commutative rings with identity, and let $f,g\in R[X]$ and nonnegative integers $m,n$. Applying $\varphi$ to every coefficient gives

$$\operatorname{Res}_{m,n}(\varphi f,\varphi g)=\varphi\bigl(\operatorname{Res}_{m,n}(f,g)\bigr).$$

The sizes are kept fixed, even when $\varphi$ lowers a degree. For example, evaluating a parameter $t$ at a value $\beta$ commutes with taking a resultant in $X$ at fixed sizes.

## Sources

- Pinned Mathlib: [Polynomial.resultant_map_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L137 "Polynomial.resultant_map_map").
