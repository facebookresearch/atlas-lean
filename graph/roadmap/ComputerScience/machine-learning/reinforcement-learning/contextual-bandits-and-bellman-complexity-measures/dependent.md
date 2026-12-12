# Dependent

An action `a` is `ε`-dependent on a list `xs` of actions with respect to `F` when every two
functions `f, g ∈ F` whose disagreement on `xs` is small, `√(∑_{x ∈ xs} (f x - g x)²) ≤ ε`, also
satisfy `|f a - g a| ≤ ε`.
