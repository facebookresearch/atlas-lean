# The deterministic relation

`D n Γ h σ τ`: the statement `Γ ⊢ σ ≤ τ` has a derivation of
height `h` by the rules DTop, DVar and DAllNeg (Pierce's system F≤D at width `n`; Álvarez Castro,
Definition 5.7). The width `n` is Pierce's: blocks have `n + 1` binders, so Álvarez Castro's width
`w`, which counts binders, is `n + 1`. The cofinite premise of DAllNeg agrees with Pierce's rule
when the type of variables `Var` has a fresh name for every finite set (`HasFresh`), as
`D.height_unique` and the conservativity theorems assume.
