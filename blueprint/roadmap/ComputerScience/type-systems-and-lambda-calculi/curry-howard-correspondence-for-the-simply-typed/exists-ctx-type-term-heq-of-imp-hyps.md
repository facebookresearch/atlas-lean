# Every implicational derivation is the translation of a term, up to heterogeneous equality

Assume equality of base types is decidable. Let $D$ be a natural-deduction derivation of a
proposition $A$ from hypotheses $\Gamma$, relative to any theory, that lies in the implicational
fragment, and assume every hypothesis in $\Gamma$ is implicational. Then there are a context
$\Delta$, a simple type $B$, equalities `ctxHyps Δ = Γ` and `B.toProp = A`, and a term of type $B$
in context $\Delta$ whose translation by `Tm.toDerivation` is heterogeneously equal to $D$: it is
$D$ once the hypotheses of $\Delta$ are identified with $\Gamma$ and the proposition of $B$ with
$A$ through the two returned equalities.
