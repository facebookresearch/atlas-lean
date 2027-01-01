# Is Unramified

A class $a ∈ H^i(K, μ_l^{⊗ j})$ of a field $K ⊇ k$, in the cohomology system `S`, is unramified
if for every geometric discrete valuation subalgebra $A$ of $K$ containing $k$, with fraction field
$K$, $a$ is the restriction of a class in $H^i(\operatorname{Spec} A, μ_l^{⊗ j})$ (Schreieder,
§2.3). Here $l$ is a natural number invertible in $k$ (hypothesis `_hl`). The definition does
not use `_hl`; it is retained because it records the source setting and is an explicit argument
threaded through `unramifiedSubgroup`, `varietyUnramified`, `LocalLift`, `LocalEvaluationData`
and their callers, so removing it would change the arity of every call.
