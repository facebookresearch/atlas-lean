# Enrichment transported by a lax monoidal functor

Let $V,W$ be monoidal categories, let $C$ be a $V$-enriched category, and let $F:V\to W$ be lax monoidal, with unit map $\epsilon:I_W\to F(I_V)$ and tensor map $\mu_{A,B}:F(A)\otimes_W F(B)\to F(A\otimes_V B)$. The object type $\operatorname{TransportEnrichment}(F,C)$ has a $W$-enriched category structure with

$$
\operatorname{Hom}(X,Y)=F(C(X,Y)).
$$

Its identity is $I_W\xrightarrow{\epsilon}F(I_V)\xrightarrow{F(\operatorname{id}_X)}F(C(X,X))$. Its composition is $\mu_{C(X,Y),C(Y,Z)}$ followed by $F$ of the composition of $C$.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean), CategoryTheory.instEnrichedCategoryTransportEnrichment, lines 124–145.
