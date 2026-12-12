/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A cyclic product of residue class groups

For positive integers `n₁, …, nₖ`, the additive group `∏ i, ZMod nᵢ` is isomorphic to
`ZMod (∏ i, nᵢ)` exactly when the `nᵢ` are pairwise coprime. One direction is the Chinese
remainder theorem `ZMod.prodEquivPi`; for the other, the projection onto any two factors makes
their product cyclic, and `AddGroup.isAddCyclic_prod_iff` then makes their orders coprime.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ZModProductCyclic

/-- **A cyclic product of residue class groups and pairwise coprimality.** Let `n₁, …, nₖ` be
positive integers, given as `n : Fin k → ℕ` with `0 < n i` for every `i`. There is an isomorphism
of additive groups between `∏ i, ZMod (n i)` and `ZMod (∏ i, n i)` if and only if
`Nat.Coprime (n i) (n j)` whenever `i ≠ j`.

Source: Thomas W. Judson, *Abstract Algebra: Theory and Applications*, edition dated 4 August 2026,
§9.2.1, Theorem 9.2.9 and Corollary 9.2.10, p. 124,
https://judsonbooks.org/aata-files/aata-20260811.pdf. -/
theorem nonempty_addEquiv_zmod_prod_iff_pairwise_coprime {k : ℕ} (n : Fin k → ℕ)
    (_hn : ∀ i, 0 < n i) :
    Nonempty ((∀ i, ZMod (n i)) ≃+ ZMod (∏ i, n i)) ↔
      Pairwise fun i j => Nat.Coprime (n i) (n j) := by
  constructor
  · rintro ⟨e⟩ i j hij
    have : IsAddCyclic (∀ l, ZMod (n l)) :=
      isAddCyclic_of_surjective e.symm.toAddMonoidHom e.symm.surjective
    let f : (∀ l, ZMod (n l)) →+ ZMod (n i) × ZMod (n j) :=
      (Pi.evalAddMonoidHom (fun l => ZMod (n l)) i).prod
        (Pi.evalAddMonoidHom (fun l => ZMod (n l)) j)
    have hf : Function.Surjective f := by
      rintro ⟨a, b⟩
      refine ⟨Function.update (Function.update (0 : ∀ l, ZMod (n l)) j b) i a, ?_⟩
      simp [f, Function.update_of_ne hij.symm]
    have hcyc := isAddCyclic_of_surjective f hf
    simpa only [Nat.card_zmod] using (AddGroup.isAddCyclic_prod_iff.mp hcyc).2.2
  · intro h
    exact ⟨(ZMod.prodEquivPi n h).toAddEquiv.symm⟩

end MathlibExt.GroupTheory.ZModProductCyclic
