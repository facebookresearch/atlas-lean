# Renaming polynomial variables along a bijection

Let $R$ be a commutative semiring and let $e:S\to T$ be a bijection between two sets, finite or infinite. The $R$-algebra homomorphism

$$\rho_e:R[X_s\mid s\in S]\longrightarrow R[Y_t\mid t\in T]$$

that fixes the coefficients and sends $X_s$ to $Y_{e(s)}$ for every $s\in S$ is an isomorphism of $R$-algebras. Its inverse is $\rho_{e^{-1}}$, which sends $Y_t$ to $X_{e^{-1}(t)}$. In particular, for $S=T$, every permutation of the variables gives an $R$-algebra automorphism of $R[X_s\mid s\in S]$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.renameEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Rename.lean#L212 "MvPolynomial.renameEquiv").
