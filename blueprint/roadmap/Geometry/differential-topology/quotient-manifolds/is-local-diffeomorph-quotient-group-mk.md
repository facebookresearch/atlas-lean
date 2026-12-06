# Is Local Diffeomorph quotient Group Mk

Let `G` be a topological group whose charted space structure makes it a `C^n` manifold with
`C^n` multiplication (for example a Lie group), and let `Γ` be a discrete subgroup. Then, for the
charted space on `G ⧸ Γ` pushed forward from `G` along the projection (a quotient covering map by
`Subgroup.isQuotientCoveringMap`), the projection `G → G ⧸ Γ` is a `C^n` local
diffeomorphism. When `G` is Hausdorff and locally compact, this charted space is definitionally
Mathlib's charted space on the orbit space of `Γ` acting by right multiplication.
