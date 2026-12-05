# The underlying category of an enriched category

Let $W$ be any monoidal category and let $C$ be a $W$-enriched category. The type $\operatorname{ForgetEnrichment}(W,C)$ carries an ordinary category structure whose morphisms are tensor-unit-shaped generalized elements:

$$
\operatorname{Hom}(X,Y)=\operatorname{Hom}_W(I_W,C(X,Y)).
$$

Its identity is the enriched identity $I_W\to C(X,X)$. For $f:I_W\to C(X,Y)$ and $g:I_W\to C(Y,Z)$, composition is

$$
I_W\xrightarrow{\lambda_{I_W}^{-1}}I_W\otimes I_W
\xrightarrow{f\otimes g}C(X,Y)\otimes C(Y,Z)
\longrightarrow C(X,Z).
$$

This construction requires no concrete-category structure on $W$.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean), CategoryTheory.categoryForgetEnrichment, lines 191–205, 234–285.
