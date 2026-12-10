/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupExtension.FiniteClasses
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Tests for finitely many extensions of a finite group by a lattice

These examples check the defining property and the cocycle identity of the cocycle of a section,
the normal form given by the coordinates, that sections with equal cocycles and equal conjugation
actions on the kernel give equivalent extensions, and the finiteness theorems for extensions of
`ℤ/2` by `ℤ` with the trivial action and for extensions by `ℤ²`.
-/

@[expose] public section

open GroupExtension

namespace MathlibExtTest.GroupTheory.GroupExtension.FiniteClasses

variable {N Q E E' : Type*} [CommGroup N] [Group Q] [Group E] [Group E']
  (ρ : Q →* MulAut N) {S : GroupExtension N E Q} {S' : GroupExtension N E' Q}

-- The defining property of the cocycle of a section.
example (σ : S.Section) (g h : Q) : σ g * σ h = S.inl (σ.cocycle g h) * σ (g * h) :=
  σ.mul_eq_inl_cocycle_mul g h

-- The cocycle identity.
example (hS : S.conjAct = ρ.comp S.rightHom) (σ : S.Section) (g h l : Q) :
    σ.cocycle g h * σ.cocycle (g * h) l = ρ g (σ.cocycle h l) * σ.cocycle g (h * l) :=
  σ.cocycle_mul_cocycle hS g h l

-- The cocycle identity in any extension, without commutativity of the kernel, twisted by the
-- conjugation action of the section.
example {N₀ E₀ : Type*} [Group N₀] [Group E₀] {S₀ : GroupExtension N₀ E₀ Q} (σ : S₀.Section)
    (g h l : Q) :
    σ.cocycle g h * σ.cocycle (g * h) l =
      S₀.conjAct (σ g) (σ.cocycle h l) * σ.cocycle g (h * l) :=
  σ.cocycle_mul_cocycle_conjAct g h l

-- Equal cocycles and equal conjugation along the sections give equivalent extensions, again
-- without commutativity of the kernel.
example {N₀ E₀ E₁ : Type*} [Group N₀] [Group E₀] [Group E₁] {S₀ : GroupExtension N₀ E₀ Q}
    {S₁ : GroupExtension N₀ E₁ Q} (σ : S₀.Section) (σ' : S₁.Section)
    (hconj : ∀ g, S₀.conjAct (σ g) = S₁.conjAct (σ' g)) (h : σ.cocycle = σ'.cocycle) :
    Nonempty (S₀.Equiv S₁) :=
  ⟨equivOfCocycleEqOfConjAct σ σ' hconj h⟩

-- Every element is written in normal form `inl n * σ g` by its coordinate.
example (σ : S.Section) (e : E) : S.inl (σ.coord e) * σ (S.rightHom e) = e :=
  σ.inl_coord_mul e

example (σ : S.Section) (n : N) (g : Q) : σ.coord (S.inl n * σ g) = n :=
  σ.coord_inl_mul n g

-- For extensions inducing the same action, sections with equal cocycles give equivalent
-- extensions, matching the normal forms.
example (hS : S.conjAct = ρ.comp S.rightHom) (hS' : S'.conjAct = ρ.comp S'.rightHom)
    (σ : S.Section) (σ' : S'.Section) (h : σ.cocycle = σ'.cocycle) (n : N) (g : Q) :
    Nonempty (S.Equiv S') ∧ homOfCocycleEq hS hS' σ σ' h (S.inl n * σ g) = S'.inl n * σ' g :=
  ⟨⟨equivOfCocycleEq hS hS' σ σ' h⟩, homOfCocycleEq_inl_mul hS hS' σ σ' h n g⟩

-- Extensions of `ℤ/2` by `ℤ` with the trivial action: finitely many groups up to isomorphism.
example : ∃ (ι : Type) (_ : Finite ι) (G : ι → Type) (_ : ∀ i, Group (G i))
    (S : ∀ i, GroupExtension (Multiplicative ℤ) (G i) (Multiplicative (ZMod 2))),
    (∀ i, (S i).conjAct = (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative ℤ)).comp
      (S i).rightHom) ∧
    ∀ (E' : Type) [Group E'] (S' : GroupExtension (Multiplicative ℤ) E' (Multiplicative (ZMod 2))),
      S'.conjAct = (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative ℤ)).comp S'.rightHom →
        ∃ i, Nonempty (G i ≃* E') :=
  exists_finite_family_mulEquiv _

-- Extensions of a finite group by `ℤ²`: finitely many equivalence classes.
example {P : Type} [Group P] [Finite P] (ρ : P →* MulAut (Multiplicative (Fin 2 → ℤ))) :
    ∃ (ι : Type) (_ : Finite ι) (G : ι → Type) (_ : ∀ i, Group (G i))
      (S : ∀ i, GroupExtension (Multiplicative (Fin 2 → ℤ)) (G i) P),
      (∀ i, (S i).conjAct = ρ.comp (S i).rightHom) ∧
      ∀ (E' : Type) [Group E'] (S' : GroupExtension (Multiplicative (Fin 2 → ℤ)) E' P),
        S'.conjAct = ρ.comp S'.rightHom → ∃ i, Nonempty ((S i).Equiv S') :=
  exists_finite_family_equiv ρ

end MathlibExtTest.GroupTheory.GroupExtension.FiniteClasses
