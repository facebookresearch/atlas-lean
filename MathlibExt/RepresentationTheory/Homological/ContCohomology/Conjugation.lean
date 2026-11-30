/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationRestriction
public import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Conjugation for continuous cohomology

For a topological group `G`, a topological representation `A` of `G` over a commutative
topological ring `k`, a subgroup `H` of `G`, an `H`-subrepresentation `B` of `A` (Mathlib's
`Subrepresentation` of the restriction of `A` to `H`, made a topological
representation by `TopRep.subrep`) and `σ : G`, the compatible pair of `σ H σ⁻¹ → H`,
`x ↦ σ⁻¹ x σ`, and `B → σ B`, `b ↦ σ b`, induces
`ContinuousCohomology.conj σ : Hⁿ(H, B) ⟶ Hⁿ(σ H σ⁻¹, σ B)`. The subgroup `σ H σ⁻¹` and the
subrepresentation `σ B` are given by their defining properties, so that `σ (τ H τ⁻¹) σ⁻¹` and
`(σ τ) H (σ τ)⁻¹` need no identification. Then:

* `ContinuousCohomology.conj_one`: `1_* = id`;
* `ContinuousCohomology.conj_mul`: `(σ τ)_* = σ_* ∘ τ_*`;
* `ContinuousCohomology.isIso_conj`: `σ_*` is an isomorphism.

`ContinuousCohomology.inflation_restriction_conjugation` collects these with inflation and
restriction (`MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationRestriction`).

## References

* R. Sharifi, *Group and Galois Cohomology*, lecture notes, Proposition 1.8.12(a) and its proof,
  pp. 30–31 (the conjugation maps `g_*` for the full module `A`, and `g₁* ∘ g₂* = (g₁ g₂)*`),
  Definition 1.8.6, p. 28, and Definition 2.2.17 with the paragraph after it, p. 68.
-/

@[expose] public section

set_option autoImplicit false

universe u v

open CategoryTheory

namespace TopRep

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]

-- An `H`-subrepresentation `B` of a topological representation `A` of `G` (Mathlib's
-- `Subrepresentation` of the restriction of `A` to `H`), as a topological representation of
-- `H` with the subspace topology. It packages Mathlib's `Subrepresentation.toRepresentation B`
-- with a topology: its underlying representation is `B.toRepresentation`.
noncomputable def subrep (A : TopRep k G) {H : Subgroup G}
    (B : Subrepresentation (A.ρ.toRepresentation.comp H.subtype)) : TopRep k H :=
  TopRep.of (X := B.toSubmodule) <| ContRepresentation.ofMonoidHom
    { toFun := fun h ↦ (A.ρ h).restrict fun _ hb ↦ B.apply_mem_toSubmodule h hb
      map_one' := by
        ext x
        simp
      map_mul' := fun g h ↦ by
        ext x
        exact (A.ρ.apply_apply g h x).symm }

end TopRep

namespace ContinuousCohomology

variable {k : Type u} [CommRing k] [TopologicalSpace k]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : TopRep k G}

-- Conjugation: for `σ : G`, subgroups `H`, `K` with `x ∈ K ↔ σ⁻¹ x σ ∈ H` (so `K = σ H σ⁻¹`),
-- an `H`-subrepresentation `B` of `A` and a `K`-subrepresentation `B'` with
-- `a ∈ B' ↔ σ⁻¹ a ∈ B` (so `B' = σ B`), the map `σ_* : Hⁿ(H, B) ⟶ Hⁿ(K, B')` induced by the
-- compatible pair of `K → H`, `x ↦ σ⁻¹ x σ`, and `B → B'`, `b ↦ σ b`.
noncomputable def conj (σ : G) {H K : Subgroup G} (hK : ∀ x, x ∈ K ↔ σ⁻¹ * x * σ ∈ H)
    {B : Subrepresentation (A.ρ.toRepresentation.comp H.subtype)}
    {B' : Subrepresentation (A.ρ.toRepresentation.comp K.subtype)}
    (hB' : ∀ a, a ∈ B' ↔ A.ρ σ⁻¹ a ∈ B) (n : ℕ) :
    continuousCohomology n (A.subrep B) ⟶ continuousCohomology n (A.subrep B') :=
  map
    { toFun := fun x : K ↦ (⟨σ⁻¹ * x * σ, (hK x).1 x.2⟩ : H)
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y : K ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group)
      continuous_toFun := Continuous.subtype_mk
        ((continuous_const.mul continuous_subtype_val).mul continuous_const) _ }
    (TopRep.ofHom
      { toContinuousLinearMap := (A.ρ σ).restrict (p := B.toSubmodule) (q := B'.toSubmodule)
          fun b hb ↦ (hB' _).2 (by
            rw [ContRepresentation.apply_apply, inv_mul_cancel, map_one]
            exact hb)
        isIntertwining' := fun x ↦ by
          ext b
          change A.ρ σ (A.ρ (σ⁻¹ * x * σ) b.1) = A.ρ x (A.ρ σ b.1)
          simp only [ContRepresentation.apply_apply]
          congr 1
          group })
    n

-- `map` along equal homomorphisms, with morphisms that agree pointwise.
private lemma map_congr {H K : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] {X : TopRep k H} {Y : TopRep k K}
    {φ φ' : K →ₜ* H} (h : φ = φ') (f : TopRep.res φ X ⟶ Y) (f' : TopRep.res φ' X ⟶ Y)
    (hf : ∀ v, f.hom v = f'.hom v) (n : ℕ) : map φ f n = map φ' f' n := by
  subst h
  congr
  ext v
  exact hf v

-- Conjugation by an element equal to `1` is the identity.
private lemma conj_eq_id (σ : G) (hσ : σ = 1) {H : Subgroup G}
    (hK : ∀ x, x ∈ H ↔ σ⁻¹ * x * σ ∈ H)
    {B : Subrepresentation (A.ρ.toRepresentation.comp H.subtype)}
    (hB' : ∀ a, a ∈ B ↔ A.ρ σ⁻¹ a ∈ B) (n : ℕ) : conj σ hK hB' n = 𝟙 _ := by
  subst hσ
  exact (map_congr (φ' := ContinuousMonoidHom.id H)
    (by ext x; change (1 : G)⁻¹ * (x : G) * 1 = x; simp) _ (𝟙 _)
    (fun v ↦ Subtype.ext (by change A.ρ 1 (Subtype.val v) = Subtype.val v; simp)) n).trans
    (map_id _ n)

-- `1_* = id`.
theorem conj_one {H : Subgroup G} (hK : ∀ x, x ∈ H ↔ (1 : G)⁻¹ * x * 1 ∈ H)
    {B : Subrepresentation (A.ρ.toRepresentation.comp H.subtype)}
    (hB' : ∀ a, a ∈ B ↔ A.ρ (1 : G)⁻¹ a ∈ B) (n : ℕ) : conj 1 hK hB' n = 𝟙 _ :=
  conj_eq_id 1 rfl hK hB' n

-- `(σ τ)_* = σ_* ∘ τ_*`, for `K₁ = τ H τ⁻¹`, `K₂ = σ K₁ σ⁻¹ = (σ τ) H (σ τ)⁻¹`, `B₁ = τ B`
-- and `B₂ = σ B₁ = (σ τ) B`.
theorem conj_mul (σ τ : G) {H K₁ K₂ : Subgroup G} (h₁ : ∀ x, x ∈ K₁ ↔ τ⁻¹ * x * τ ∈ H)
    (h₂ : ∀ x, x ∈ K₂ ↔ σ⁻¹ * x * σ ∈ K₁)
    (h₁₂ : ∀ x, x ∈ K₂ ↔ (σ * τ)⁻¹ * x * (σ * τ) ∈ H)
    {B : Subrepresentation (A.ρ.toRepresentation.comp H.subtype)}
    {B₁ : Subrepresentation (A.ρ.toRepresentation.comp K₁.subtype)}
    {B₂ : Subrepresentation (A.ρ.toRepresentation.comp K₂.subtype)}
    (hB₁ : ∀ a, a ∈ B₁ ↔ A.ρ τ⁻¹ a ∈ B) (hB₂ : ∀ a, a ∈ B₂ ↔ A.ρ σ⁻¹ a ∈ B₁)
    (hB₁₂ : ∀ a, a ∈ B₂ ↔ A.ρ (σ * τ)⁻¹ a ∈ B) (n : ℕ) :
    conj τ h₁ hB₁ n ≫ conj σ h₂ hB₂ n = conj (σ * τ) h₁₂ hB₁₂ n := by
  refine (map_comp _ _ _ _ n).symm.trans (map_congr ?_ _ _ (fun v ↦ ?_) n)
  · ext x
    change τ⁻¹ * (σ⁻¹ * (x : G) * σ) * τ = (σ * τ)⁻¹ * (x : G) * (σ * τ)
    group
  · ext
    exact A.ρ.apply_apply σ τ v.1

-- `σ_*` is an isomorphism, with inverse `(σ⁻¹)_*`.
theorem isIso_conj (σ : G) {H K : Subgroup G} (hK : ∀ x, x ∈ K ↔ σ⁻¹ * x * σ ∈ H)
    {B : Subrepresentation (A.ρ.toRepresentation.comp H.subtype)}
    {B' : Subrepresentation (A.ρ.toRepresentation.comp K.subtype)}
    (hB' : ∀ a, a ∈ B' ↔ A.ρ σ⁻¹ a ∈ B) (n : ℕ) : IsIso (conj σ hK hB' n) := by
  have hH : ∀ x, x ∈ H ↔ σ⁻¹⁻¹ * x * σ⁻¹ ∈ K := fun x ↦ by
    rw [hK, inv_inv]
    group
  have hB : ∀ a, a ∈ B ↔ A.ρ σ⁻¹⁻¹ a ∈ B' := fun a ↦ by
    rw [hB', inv_inv, ContRepresentation.apply_apply, inv_mul_cancel, map_one]
    rfl
  refine ⟨conj σ⁻¹ hH hB n, ?_, ?_⟩
  · rw [conj_mul σ⁻¹ σ hK hH (fun x ↦ by simp) hB' hB (fun a ↦ by simp)]
    exact conj_eq_id _ (inv_mul_cancel σ) _ _ n
  · rw [conj_mul σ σ⁻¹ hH hK (fun x ↦ by simp) hB hB' (fun a ↦ by simp)]
    exact conj_eq_id _ (mul_inv_cancel σ) _ _ n

/-- **Inflation, restriction and conjugation.** Let `G` be a topological group and `A` a
topological representation of `G` over a commutative topological ring `k` (for example `G`
profinite and `A` a discrete `G`-module). The following are maps of continuous cohomology induced,
through Mathlib's `ContinuousCohomology.map`, by compatible pairs `(φ : G' → G, f : A → A')`,
`f(φ(σ') a) = σ' f(a)`, which act on cochains by `x ↦ f ∘ x ∘ φ`; for every `n ≥ 0`:

1. **Conjugation.** For a subgroup `H`, an `H`-submodule `B` of `A` (a Mathlib
   `Subrepresentation` of the restriction of `A` to `H`) and `σ ∈ G`, the pair
   `ˢH → H`, `τ ↦ σ⁻¹ τ σ`, and `B → σ B`, `b ↦ σ b`, where `ˢH = σ H σ⁻¹`, induces
   `σ_* : Hⁿ(H, B) → Hⁿ(ˢH, σ B)` (`ContinuousCohomology.conj`), an isomorphism with
   `1_* = id` and `(σ τ)_* = σ_* τ_*`. Here `ˢH` and `σ B` are any subgroup `K` and
   `K`-submodule `B'` with `x ∈ K ↔ σ⁻¹ x σ ∈ H` and `a ∈ B' ↔ σ⁻¹ a ∈ B`.
2. **Inflation.** For a normal subgroup `H`, the projection `G → G ⧸ H` and the inclusion
   `A^H → A` induce `inf : Hⁿ(G ⧸ H, A^H) → Hⁿ(G, A)` (`ContinuousCohomology.inflation`), with
   `A^H` the topological representation `TopRep.quotientToInvariants A H`.
3. **Restriction.** For a subgroup `H`, the inclusion `H → G` and the identity of `A` induce
   `res : Hⁿ(G, A) → Hⁿ(H, A)` (`ContinuousCohomology.restriction`).

Subgroups carry the subspace topology; they need not be closed. -/
theorem inflation_restriction_conjugation (A : TopRep k G) (n : ℕ) :
    (∀ (σ : G) {H K : Subgroup G} (hK : ∀ x, x ∈ K ↔ σ⁻¹ * x * σ ∈ H)
        {B : Subrepresentation (A.ρ.toRepresentation.comp H.subtype)}
        {B' : Subrepresentation (A.ρ.toRepresentation.comp K.subtype)}
        (hB' : ∀ a, a ∈ B' ↔ A.ρ σ⁻¹ a ∈ B),
        conj σ hK hB' n =
          map
            { toFun := fun x : K ↦ (⟨σ⁻¹ * x * σ, (hK x).1 x.2⟩ : H)
              map_one' := Subtype.ext (by simp)
              map_mul' := fun x y : K ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group)
              continuous_toFun := Continuous.subtype_mk
                ((continuous_const.mul continuous_subtype_val).mul continuous_const) _ }
            (TopRep.ofHom
              { toContinuousLinearMap := (A.ρ σ).restrict (p := B.toSubmodule)
                  (q := B'.toSubmodule) fun b hb ↦ (hB' _).2 (by
                    rw [ContRepresentation.apply_apply, inv_mul_cancel, map_one]
                    exact hb)
                isIntertwining' := fun x ↦ by
                  ext b
                  change A.ρ σ (A.ρ (σ⁻¹ * x * σ) b.1) = A.ρ x (A.ρ σ b.1)
                  simp only [ContRepresentation.apply_apply]
                  congr 1
                  group })
            n ∧
          IsIso (conj σ hK hB' n)) ∧
      (∀ {H : Subgroup G} (hK : ∀ x, x ∈ H ↔ (1 : G)⁻¹ * x * 1 ∈ H)
        {B : Subrepresentation (A.ρ.toRepresentation.comp H.subtype)}
        (hB' : ∀ a, a ∈ B ↔ A.ρ (1 : G)⁻¹ a ∈ B), conj 1 hK hB' n = 𝟙 _) ∧
      (∀ (σ τ : G) {H K₁ K₂ : Subgroup G} (h₁ : ∀ x, x ∈ K₁ ↔ τ⁻¹ * x * τ ∈ H)
        (h₂ : ∀ x, x ∈ K₂ ↔ σ⁻¹ * x * σ ∈ K₁)
        (h₁₂ : ∀ x, x ∈ K₂ ↔ (σ * τ)⁻¹ * x * (σ * τ) ∈ H)
        {B : Subrepresentation (A.ρ.toRepresentation.comp H.subtype)}
        {B₁ : Subrepresentation (A.ρ.toRepresentation.comp K₁.subtype)}
        {B₂ : Subrepresentation (A.ρ.toRepresentation.comp K₂.subtype)}
        (hB₁ : ∀ a, a ∈ B₁ ↔ A.ρ τ⁻¹ a ∈ B) (hB₂ : ∀ a, a ∈ B₂ ↔ A.ρ σ⁻¹ a ∈ B₁)
        (hB₁₂ : ∀ a, a ∈ B₂ ↔ A.ρ (σ * τ)⁻¹ a ∈ B),
        conj τ h₁ hB₁ n ≫ conj σ h₂ hB₂ n = conj (σ * τ) h₁₂ hB₁₂ n) ∧
      (∀ (H : Subgroup G) [H.Normal],
        inflation H A n =
          map ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
            (TopRep.ofHom ⟨Submodule.subtypeL
              (Representation.invariants (A.ρ.toRepresentation.comp H.subtype)), fun _ ↦ by
                ext
                rfl⟩) n) ∧
      ∀ H : Subgroup G, restriction H A n = map ⟨H.subtype, continuous_subtype_val⟩ (𝟙 _) n :=
  ⟨fun σ _ _ hK _ _ hB' ↦ ⟨rfl, isIso_conj σ hK hB' n⟩, fun hK _ hB' ↦ conj_one hK hB' n,
    fun σ τ _ _ _ h₁ h₂ h₁₂ _ _ _ hB₁ hB₂ hB₁₂ ↦ conj_mul σ τ h₁ h₂ h₁₂ hB₁ hB₂ hB₁₂ n,
    fun _ _ ↦ rfl, fun _ ↦ rfl⟩

end ContinuousCohomology

end
