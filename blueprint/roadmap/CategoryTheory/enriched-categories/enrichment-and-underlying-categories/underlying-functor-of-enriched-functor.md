# The ordinary functor induced by an enriched functor

Let $W$ be a monoidal category, let $C,D$ be $W$-enriched categories, and let $F:C\to D$ be a $W$-enriched functor. It induces an ordinary functor

$$
\operatorname{ForgetEnrichment}(W,C)\longrightarrow\operatorname{ForgetEnrichment}(W,D).
$$

It sends $X$ to $FX$ and sends a morphism $f:I_W\to C(X,Y)$ to $F_{X,Y}\circ f:I_W\to D(FX,FY)$.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean), CategoryTheory.EnrichedFunctor.forget, lines 345–359.
