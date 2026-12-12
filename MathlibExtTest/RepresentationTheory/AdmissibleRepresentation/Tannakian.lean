/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.AdmissibleRepresentation.Tannakian

/-! Tests for the collected statement on admissible representations for a regular ring of
periods: its clauses applied to the trivial representation and to a field with any action. The
universes of the representations quantified in the statement are given explicitly. -/

open scoped TensorProduct

open Representation

universe u

variable {F G S : Type*} {V W : Type u} [Field F] [Group G] [CommRing S] [Algebra F S]
  [IsDomain S] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [AddCommGroup W]
  [Module F W] [FiniteDimensional F W] {act : G →* (S →ₐ[F] S)}

-- The ring of invariants of a regular ring is a field, and `α_V` is injective for every `V`.
example (hS : IsRegularPeriodRing act ⊤) (ρ : Representation F G V) :
    IsField (fixedSubalgebra S act ⊤) ∧ Function.Injective (ρ.comparison act ⊤) :=
  ⟨(IsRegularPeriodRing.admissible_representations.{_, _, _, u, u, u} hS).1,
    ((IsRegularPeriodRing.admissible_representations.{_, _, _, u, u, u} hS).2.1 ρ).1⟩

-- The dimension criterion.
example (hS : IsRegularPeriodRing act ⊤) (ρ : Representation F G V) :
    Module.finrank (fixedSubalgebra S act ⊤) (ρ.periods act ⊤) = Module.finrank F V ↔
      Function.Bijective (ρ.comparison act ⊤) :=
  ((IsRegularPeriodRing.admissible_representations.{_, _, _, u, u, u} hS).2.1 ρ).2.2

-- The trivial representation is admissible, so are its quotients, its dual and its tensor
-- square, and `D_S` is compatible with its tensor square.
example (hS : IsRegularPeriodRing act ⊤) (W' : Subrepresentation (trivial F G V)) :
    Function.Bijective (W'.quotient.comparison act ⊤) ∧
      Function.Bijective ((trivial F G V).dual.comparison act ⊤) ∧
      Function.Bijective (periodsTensor (trivial F G V) (trivial F G V) act ⊤) := by
  have h : (trivial F G V).HasFixedBasis act ⊤ :=
    ⟨_, Algebra.TensorProduct.basis S (Module.finBasis F V), fun i g _ => by
      rw [Algebra.TensorProduct.basis_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        map_one, trivial_apply]⟩
  have hb := h.comparison_bijective
  have H := IsRegularPeriodRing.admissible_representations.{_, _, _, u, u, u} hS
  exact ⟨(H.2.2.1 _ W' hb).2, (H.2.2.2.2.1 _ hb).1, (H.2.2.2.1 _ _ hb hb).2.2⟩

-- For a field with any action, `D_S` is faithful on admissible representations.
example {L : Type*} [Field L] [Algebra F L] (act : G →* (L →ₐ[F] L)) {ρ : Representation F G V}
    {σ : Representation F G W} (hρ : Function.Bijective (ρ.comparison act ⊤))
    (hσ : Function.Bijective (σ.comparison act ⊤)) {f f' : ρ.IntertwiningMap σ}
    (hff' : periodsMap act ⊤ f = periodsMap act ⊤ f') : f = f' :=
  (IsRegularPeriodRing.admissible_representations.{_, _, _, u, u, u}
    (isRegularPeriodRing_of_isField (Field.toIsField L) act ⊤)).2.2.2.2.2.2 ρ σ f f' hρ hσ hff'
