# A representation attached to `(k, ε, (a_p))`

`IsAttached O N ℓ k ε a ρ ι`, for a field `F`
with an embedding `ι : F → k_λ` (the residue field of `O`) and `ρ : GQ →* GL₂(F)`, says:
* `ι` identifies `F` with `k_f` (`kf`);
* `ρ` is semisimple: `F²` is a semisimple module over the group algebra `F[GQ]`, through the
  representation `(Matrix.GeneralLinearGroup.stdRep (Fin 2) F).comp ρ`, in which `σ` acts on
  column vectors by `v ↦ ρ(σ) *ᵥ v`. By Mathlib's
  `Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule`, this is
  `Representation.IsSemisimpleRepresentation` of that representation;
* the kernel of `ρ` is open, that is `ρ` is continuous for the discrete topology on `GL₂(F)`;
* for every prime `p ∤ Nℓ` and every maximal ideal `𝔭` of `ℤ̄` over `p`, `ρ` is trivial on the
  inertia group of `𝔭`, and every arithmetic Frobenius element `σ` at `𝔭` has
  `ι(Tr ρ(σ)) = a p` and `ι(det ρ(σ))` equal to the residue of `ε(p) p^(k-1)` (6.7.1); this can
  hold only when `ε(p) p^(k-1)` lies in `O`, as it does when the values of `ε` lie in `O`.

These are the local-ring versions of Deligne–Serre's conditions; they are those conditions for a
number-field datum as in the module documentation.

## Sources

- Deligne–Serre, Théorème 6.7 and (6.7.1), p. 522.
