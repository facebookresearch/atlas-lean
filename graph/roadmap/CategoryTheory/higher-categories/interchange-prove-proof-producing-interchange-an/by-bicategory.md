# By Bicategory

Close a 2-cell equation by eliminating trivial endpoint transports via
`eqToHom_refl` / `eqToIso_refl` before bicategorical coherence. `eqToHom_refl`
handles arbitrary proofs `p : X = X`, not merely syntactic `rfl`, normalising
`eqToHom p = 𝟙` and `eqToIso p = Iso.refl` to expose identities such as
`eqToHom h ≫ η = η` for `bicategory`. Uses `-failIfUnchanged` to stay
proof-producing when no transport is present; exact proof checking via
`isDefEq` and expected-type hints ensures soundness.
