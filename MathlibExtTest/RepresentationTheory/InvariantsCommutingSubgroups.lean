/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.InvariantsCommutingSubgroups
import Mathlib.Tactic

namespace MathlibExtTest.RepresentationTheory.InvariantsCommutingSubgroups

open Representation

-- A vector fixed by `⨆ H i` that is a sum of vectors fixed by the `K i` is a sum of vectors
-- fixed by the `(⨆ H j) ⊔ K i`; no finite dimension is assumed.
example {G V ι : Type} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (s : Finset ι) (H K L : ι → Subgroup G)
    (hHL : ∀ i, H i ≤ L i) (hKL : ∀ i, K i ≤ L i)
    (hL : ∀ i j, i ≠ j → ∀ x ∈ L i, ∀ y ∈ L j, Commute x y) (v : V)
    (hH : v ∈ invariants (ρ.comp (⨆ i ∈ s, H i).subtype))
    (hK : v ∈ ⨆ i ∈ s, invariants (ρ.comp (K i).subtype)) :
    v ∈ ⨆ i ∈ s, invariants (ρ.comp ((⨆ j ∈ s, H j) ⊔ K i).subtype) :=
  invariants_iSup_inf_iSup_invariants_le ρ s H K L hHL hKL hL ⟨hH, hK⟩

-- In a finite abelian group all elements commute, so `L i = ⊤` works for any families.
example {G V ι : Type} [CommGroup G] [Finite G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (s : Finset ι) (H K : ι → Subgroup G) :
    invariants (ρ.comp (⨆ i ∈ s, H i).subtype) ⊓
        (⨆ i ∈ s, invariants (ρ.comp (K i).subtype)) ≤
      ⨆ i ∈ s, invariants (ρ.comp ((⨆ j ∈ s, H j) ⊔ K i).subtype) :=
  invariants_iSup_inf_iSup_invariants_le ρ s H K (fun _ => ⊤) (fun _ => le_top)
    (fun _ => le_top) fun _ _ _ x _ y _ => Commute.all x y

-- One index: vectors fixed by `H` and by `K` are fixed by `H ⊔ K`.
example {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H K : Subgroup G) :
    invariants (ρ.comp (⨆ i ∈ ({()} : Finset Unit), H).subtype) ⊓
        (⨆ i ∈ ({()} : Finset Unit), invariants (ρ.comp K.subtype)) ≤
      ⨆ i ∈ ({()} : Finset Unit),
        invariants (ρ.comp ((⨆ j ∈ ({()} : Finset Unit), H) ⊔ K).subtype) :=
  invariants_iSup_inf_iSup_invariants_le ρ {()} (fun _ => H) (fun _ => K) (fun _ => ⊤)
    (fun _ => le_top) (fun _ => le_top) fun i j hij => absurd (Subsingleton.elim i j) hij

end MathlibExtTest.RepresentationTheory.InvariantsCommutingSubgroups
