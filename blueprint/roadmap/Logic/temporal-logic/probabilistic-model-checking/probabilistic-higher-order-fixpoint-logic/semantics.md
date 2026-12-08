# Semantics

A semantics of PHFL formulas over the Markov chain `M`: `eval` sends a formula of type `τ`
in context `Γ` to a map from environments to the domain of `τ`, monotone in the environment,
such that atoms are the indicators of their labels, variables read the environment, disjunction
and conjunction are pointwise maximum and minimum, `[φ]_J` is the indicator of `J`, `□` and `♦`
are the minimum and maximum over successors, `○` is the transition-weighted sum, `μ` and `ν` are
least and greatest fixpoints, and `λ` and application are abstraction and application.
