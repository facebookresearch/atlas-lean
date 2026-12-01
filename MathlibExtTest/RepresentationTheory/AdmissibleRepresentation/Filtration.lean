/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.AdmissibleRepresentation.Filtration

/-! Tests for filtered rings of periods: `Fil^i D_S(V)` lies in `D_S(V)` and decreases with `i`, it
is exhaustive and separated whatever the dimension of `V`, it is a filtration of the `S^H`-vector
space `D_S(V)` when `S^H` is a field, an `F`-linear map with kernel `Fil^{i+1} D_S(V)` induces an
injection of `gr^i D_S(V)`, and over a regular ring the filtration is finite with
`dim D_S(V) = Σᵢ dim gr^i D_S(V)`, with no finiteness assumption on `S^H` over `F`. -/

open scoped TensorProduct

open Representation

variable {F G S V : Type*} [Field F] [Group G] [CommRing S] [Algebra F S] [AddCommGroup V]
  [Module F V]

-- `Fil^i D_S(V)` lies in `D_S(V)` and decreases with `i`.
example (ρ : Representation F G V) (act : G → S →ₐ[F] S) (H : Subgroup G)
    (fil : DecreasingFiltration F S)
    (hfil : ∀ i, ∀ c ∈ fixedSubalgebra S act H, ∀ x ∈ fil.Fil i, c * x ∈ fil.Fil i)
    {i j : ℤ} (hij : i ≤ j) {x : S ⊗[F] V} (hx : x ∈ ρ.periodsFiltration act H fil hfil j) :
    x ∈ ρ.periods act H ∧ x ∈ ρ.periodsFiltration act H fil hfil i :=
  ⟨ρ.periodsFiltration_le_periods act H fil hfil j hx,
    ρ.periodsFiltration_antitone act H fil hfil hij hx⟩

-- The filtration of `D_S(V)` is exhaustive and separated, for every `V`.
example (ρ : Representation F G V) (act : G → S →ₐ[F] S) (H : Subgroup G)
    (fil : DecreasingFiltration F S)
    (hfil : ∀ i, ∀ c ∈ fixedSubalgebra S act H, ∀ x ∈ fil.Fil i, c * x ∈ fil.Fil i)
    {x : S ⊗[F] V} (hx : x ∈ ρ.periods act H) :
    (∃ i, x ∈ ρ.periodsFiltration act H fil hfil i) ∧
      ((∀ i, x ∈ ρ.periodsFiltration act H fil hfil i) → x = 0) :=
  ⟨ρ.exists_mem_periodsFiltration act H fil hfil hx,
    ρ.eq_zero_of_forall_mem_periodsFiltration act H fil hfil⟩

-- When `S^H` is a field, the steps of the filtered vector space `D_S(V)` are the `Fil^i D_S(V)`.
example (ρ : Representation F G V) (act : G → S →ₐ[F] S) (H : Subgroup G)
    (hE : IsField (fixedSubalgebra S act H)) (fil : DecreasingFiltration F S)
    (hfil : ∀ i, ∀ c ∈ fixedSubalgebra S act H, ∀ x ∈ fil.Fil i, c * x ∈ fil.Fil i) (i : ℤ)
    (x : ρ.periods act H) :
    letI := hE.toField
    x ∈ (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i ↔
      (x : S ⊗[F] V) ∈ ρ.periodsFiltration act H fil hfil i :=
  ρ.mem_periodsDecreasingFiltration act H hE fil hfil

-- An `F`-linear map on `Fil^i D_S(V)` with kernel `Fil^{i+1} D_S(V)` induces an injection of
-- `gr^i D_S(V)` sending the class of `x` to its value at `x`.
example (ρ : Representation F G V) (act : G → S →ₐ[F] S) (H : Subgroup G)
    (hE : IsField (fixedSubalgebra S act H)) (fil : DecreasingFiltration F S)
    (hfil : ∀ i, ∀ c ∈ fixedSubalgebra S act H, ∀ x ∈ fil.Fil i, c * x ∈ fil.Fil i) {i : ℤ}
    {W : Type*} [AddCommGroup W] [Module F W]
    (f : (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i) →ₗ[F] W)
    (hf : ∀ x, f x = 0 ↔ (x : ρ.periods act H) ∈
      (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil (i + 1)))
    (x : letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i) :
    Function.Injective (ρ.periodsGrLift act H hE fil hfil f fun x hx => (hf x).2 hx) ∧
      ρ.periodsGrLift act H hE fil hfil f (fun x hx => (hf x).2 hx)
        (ρ.periodsGrMk act H hE fil hfil x) = f x :=
  ⟨periodsGrLift_injective f _ fun x => (hf x).1, periodsGrLift_mk f _ x⟩

-- Over a regular ring, the filtration of `D_S(V)` is finite and
-- `dim_{S^H} D_S(V) = Σᵢ dim_{S^H} gr^i D_S(V)`, the sum having finite support, without assuming
-- `S^H` finite over `F`.
example [IsDomain S] (act : G →* (S →ₐ[F] S)) (H : Subgroup G) (hS : IsRegularPeriodRing act H)
    (ρ : Representation F G V) [FiniteDimensional F V] (fil : DecreasingFiltration F S)
    (hfil : ∀ i, ∀ c ∈ fixedSubalgebra S act H, ∀ x ∈ fil.Fil i, c * x ∈ fil.Fil i) :
    (∃ a, ∀ i ≤ a, ρ.periodsFiltration act H fil hfil i = ρ.periods act H) ∧
      (∃ b, ∀ i, b ≤ i → ρ.periodsFiltration act H fil hfil i = ⊥) ∧
      (Function.support fun i => Module.finrank (fixedSubalgebra S act H)
        (letI := hS.isField.toField;
          (ρ.periodsDecreasingFiltration act H hS.isField fil hfil).gr i)).Finite ∧
      Module.finrank (fixedSubalgebra S act H) (ρ.periods act H) =
        ∑ᶠ i, Module.finrank (fixedSubalgebra S act H)
          (letI := hS.isField.toField;
            (ρ.periodsDecreasingFiltration act H hS.isField fil hfil).gr i) :=
  ⟨ρ.exists_periodsFiltration_eq_periods hS fil hfil, ρ.exists_periodsFiltration_eq_bot hS fil hfil,
    ρ.finite_support_finrank_gr hS fil hfil, ρ.finrank_periods_eq_finsum_finrank_gr hS fil hfil⟩
