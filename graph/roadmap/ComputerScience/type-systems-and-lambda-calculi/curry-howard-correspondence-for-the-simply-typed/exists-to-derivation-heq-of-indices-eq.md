# Curry-Howard, converse for the implicational fragment

Assume equality of base types is
decidable. Let $D$ be a natural-deduction derivation of a proposition $A$ from hypotheses
$\Gamma$, relative to any theory, that lies in the implicational fragment. Then for every context
$\Delta$ whose hypotheses are exactly $\Gamma$ and every simple type $B$ whose proposition is
$A$, some term of type $B$ in context $\Delta$ has a translation by `Tm.toDerivation` that is
heterogeneously equal to $D$: it is $D$ once $\Gamma$ is identified with the hypotheses of
$\Delta$ and $A$ with the proposition of $B$ through these two equalities. This is a converse of
`curry_howard`, at the level of derivations.
