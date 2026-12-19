/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.AdmissibleRepresentation.Dual
public import MathlibExt.RepresentationTheory.AdmissibleRepresentation.Exact
public import MathlibExt.RepresentationTheory.AdmissibleRepresentation.Tensor

/-!
# Admissible representations for a regular ring of periods

This file collects, in one statement, the properties of admissible representations for a regular
ring of periods proved in `MathlibExt.RepresentationTheory.AdmissibleRepresentation.Regular`,
`….Exact`, `….Tensor` and `….Dual`: for a group `G` acting on a commutative `F`-algebra `S` by
`F`-algebra maps, with `S` an `(F, G)`-regular ring (`Representation.IsRegularPeriodRing`), the ring
`E = S^G` is a field, and for finite-dimensional representations `V` of `G` the comparison map
`α_V : S ⊗_E D_S(V) → S ⊗_F V` is injective, `dim_E D_S(V) ≤ dim_F V` with equality exactly when
`α_V` is an isomorphism, the representations with `α_V` an isomorphism are closed under
subrepresentations, quotients, direct sums, tensor products and duals, and on them `D_S` is exact
and faithful and compatible with tensor products and duals
(`Representation.IsRegularPeriodRing.admissible_representations`).

As in the files it collects, the actions are abstract group actions: no topology is involved and
continuity is never assumed. The universes of the representations quantified in the statement are
universe parameters of the theorem, which a use names explicitly, as in
`IsRegularPeriodRing.admissible_representations.{_, _, _, u, u, u}`.
-/

@[expose] public section

open scoped TensorProduct

universe uF uG uS u₁ u₂ u₃

namespace Representation

namespace IsRegularPeriodRing

variable {F : Type uF} {G : Type uG} {S : Type uS} [Field F] [Group G] [CommRing S] [Algebra F S]
  [IsDomain S] {act : G →* (S →ₐ[F] S)}

/-- For a regular ring and a finite-dimensional `V`, `V` is admissible in the dimension form if
and only if `α_V` is an isomorphism. -/
private theorem isAdmissible_iff {H : Subgroup G} (hS : IsRegularPeriodRing act H) {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ρ : Representation F G V) :
    ρ.IsAdmissible act H ↔ Function.Bijective (ρ.comparison act H) :=
  hS.isAdmissible_iff_comparison_bijective ρ

/-- **Admissible representations for a regular ring of periods.** Let `F` be a field, `G` a group
acting on a commutative `F`-algebra `S` by `F`-algebra maps through `act : G →* (S →ₐ[F] S)`, and
`E = S^G` (`Representation.fixedSubalgebra S act ⊤`). Suppose that `S` is `(F, G)`-regular
(`Representation.IsRegularPeriodRing act ⊤`): `S` is a domain, every element of the fraction field
of `S` fixed by `G` lies in `S`, and every nonzero `b ∈ S` such that the line `F b` is stable under
`G` is a unit. For a representation `ρ` of `G` on a finite-dimensional `F`-vector space `V`, let
`D_S(V) = (S ⊗_F V)^G` (`Representation.periods`), an `E`-module, and
`α_V : S ⊗_E D_S(V) → S ⊗_F V`, `s ⊗ x ↦ s • x`, the comparison map
(`Representation.comparison`); call `V` admissible when `α_V` is bijective. Then:

* `E` is a field;
* for every finite-dimensional `V`, `α_V` is injective, `dim_E D_S(V) ≤ dim_F V`, and equality
  holds if and only if `α_V` is bijective;
* every subrepresentation and every quotient of an admissible `V` is admissible;
* if `V` and `W` are admissible, then so are `V × W` and `V ⊗_F W`, and the natural map
  `D_S(V) ⊗_E D_S(W) → D_S(V ⊗_F W)` (`Representation.periodsTensor`) is bijective;
* if `V` is admissible, then so is its dual `V*` (`Representation.dual`), and the natural map
  `D_S(V*) → D_S(V)*` (`Representation.periodsDual`) is bijective;
* `D_S` is exact on admissible representations: for intertwining maps `f : V₁ → V₂` and
  `g : V₂ → V₃` between admissible representations forming a short exact sequence
  `0 → V₁ → V₂ → V₃ → 0`, the sequence `0 → D_S(V₁) → D_S(V₂) → D_S(V₃) → 0` of the induced maps
  (`Representation.periodsMap`) is exact;
* `D_S` is faithful on admissible representations: intertwining maps `f, f' : V → W` between
  admissible representations with `D_S(f) = D_S(f')` are equal.

The actions are abstract group actions: the source's topologies on `G`, `F` and `S` and the
continuity of the actions are not assumed, since none of the statements uses them. In the exactness
and faithfulness clauses the admissibility of every representation is assumed, as on the full
subcategory of admissible representations, although the proof uses it only for `V₂` and for `V`.

Source: J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF
of 2022-05-26), §3.1, Definition 3.9 (`(F, G)`-regular rings), Definition 3.13 (`B`-admissible
representations) and Theorem 3.14 (1)–(2). -/
theorem admissible_representations (hS : IsRegularPeriodRing act ⊤) :
    IsField (fixedSubalgebra S act ⊤) ∧
    (∀ {V : Type u₁} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (ρ : Representation F G V),
      Function.Injective (ρ.comparison act ⊤) ∧
        Module.finrank (fixedSubalgebra S act ⊤) (ρ.periods act ⊤) ≤ Module.finrank F V ∧
        (Module.finrank (fixedSubalgebra S act ⊤) (ρ.periods act ⊤) = Module.finrank F V ↔
          Function.Bijective (ρ.comparison act ⊤))) ∧
    (∀ {V : Type u₁} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (ρ : Representation F G V) (W : Subrepresentation ρ),
      Function.Bijective (ρ.comparison act ⊤) →
        Function.Bijective (W.toRepresentation.comparison act ⊤) ∧
          Function.Bijective (W.quotient.comparison act ⊤)) ∧
    (∀ {V : Type u₁} {W : Type u₂} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        [AddCommGroup W] [Module F W] [FiniteDimensional F W]
        (ρ : Representation F G V) (σ : Representation F G W),
      Function.Bijective (ρ.comparison act ⊤) → Function.Bijective (σ.comparison act ⊤) →
        Function.Bijective ((ρ.prod σ).comparison act ⊤) ∧
          Function.Bijective ((ρ.tprod σ).comparison act ⊤) ∧
          Function.Bijective (periodsTensor ρ σ act ⊤)) ∧
    (∀ {V : Type u₁} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (ρ : Representation F G V),
      Function.Bijective (ρ.comparison act ⊤) →
        Function.Bijective (ρ.dual.comparison act ⊤) ∧
          Function.Bijective (ρ.periodsDual act ⊤)) ∧
    (∀ {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃} [AddCommGroup V₁] [Module F V₁]
        [FiniteDimensional F V₁] [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
        [AddCommGroup V₃] [Module F V₃] [FiniteDimensional F V₃]
        (ρ₁ : Representation F G V₁) (ρ₂ : Representation F G V₂) (ρ₃ : Representation F G V₃)
        (f : ρ₁.IntertwiningMap ρ₂) (g : ρ₂.IntertwiningMap ρ₃),
      Function.Bijective (ρ₁.comparison act ⊤) → Function.Bijective (ρ₂.comparison act ⊤) →
        Function.Bijective (ρ₃.comparison act ⊤) →
        Function.Injective f → Function.Surjective g → Function.Exact f g →
        Function.Injective (periodsMap act ⊤ f) ∧
          Function.Exact (periodsMap act ⊤ f) (periodsMap act ⊤ g) ∧
          Function.Surjective (periodsMap act ⊤ g)) ∧
    (∀ {V : Type u₁} {W : Type u₂} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        [AddCommGroup W] [Module F W] [FiniteDimensional F W]
        (ρ : Representation F G V) (σ : Representation F G W) (f f' : ρ.IntertwiningMap σ),
      Function.Bijective (ρ.comparison act ⊤) → Function.Bijective (σ.comparison act ⊤) →
        periodsMap act ⊤ f = periodsMap act ⊤ f' → f = f') := by
  refine ⟨hS.isField, fun ρ => ⟨hS.comparison_injective ρ, hS.finrank_periods_le ρ,
    hS.finrank_periods_eq_iff ρ⟩, fun ρ W h => ?_, fun ρ σ hρ hσ => ?_, fun ρ h => ?_,
    fun ρ₁ ρ₂ ρ₃ f g _ h₂ _ hf hg hfg => ?_, fun ρ σ f f' hρ _ hff' => ?_⟩
  · rw [← isAdmissible_iff hS] at h
    rw [← isAdmissible_iff hS, ← isAdmissible_iff hS]
    exact ⟨hS.isAdmissible_toRepresentation h W, hS.isAdmissible_quotient h W⟩
  · rw [← isAdmissible_iff hS] at hρ hσ
    rw [← isAdmissible_iff hS, ← isAdmissible_iff hS]
    exact ⟨hS.isAdmissible_prod_iff.2 ⟨hρ, hσ⟩, hS.isAdmissible_tprod hρ hσ,
      hS.periodsTensor_bijective hρ hσ⟩
  · rw [← isAdmissible_iff hS] at h
    rw [← isAdmissible_iff hS]
    exact ⟨hS.isAdmissible_dual h, hS.periodsDual_bijective h⟩
  · rw [← isAdmissible_iff hS] at h₂
    exact hS.shortExact_periodsMap hf hg hfg h₂
  · rw [← isAdmissible_iff hS] at hρ
    exact hS.eq_of_periodsMap_eq hρ hff'

end IsRegularPeriodRing

end Representation
