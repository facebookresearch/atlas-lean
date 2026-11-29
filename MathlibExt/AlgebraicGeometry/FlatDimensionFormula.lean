/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# The dimension formula for flat morphisms, and codimension-one points over a Dedekind base

* `AlgebraicGeometry.ringKrullDim_stalk_eq_add_of_flat`: for a flat morphism `f : X ⟶ Y` with
  noetherian local rings, `dim 𝒪_{X,x} = dim 𝒪_{Y,f x} + dim 𝒪_{X,x} / m_{f x} 𝒪_{X,x}`, from
  Mathlib's `Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown` (flat maps have going down);
* `AlgebraicGeometry.ringKrullDim_stalk_quotient_eq_zero_iff`: the local ring of the fibre at `x`
  has dimension `0` if and only if `x` is a generic point of its fibre, through
  `Scheme.fromSpecStalk`;
* over a Dedekind domain `R`, for `g : X ⟶ Spec R` flat and locally of finite type and `x` over a
  nonzero prime: `dim 𝒪_{X,x} = 1 + dim 𝒪_{X,x} / m_{g x} 𝒪_{X,x}`
  (`ringKrullDim_stalk_eq_one_add_of_isDedekindDomain`); `x` has codimension `1` if and only if it
  is a generic point of its fibre (`ringKrullDim_stalk_eq_one_iff_of_isDedekindDomain`); and every
  point of codimension at most `1` lies over the generic point of `Spec R` or is a generic point of
  a closed fibre (`eq_bot_or_of_ringKrullDim_stalk_le_one_of_isDedekindDomain`); the three together
  are `ringKrullDim_stalk_of_flat_of_isDedekindDomain`.

Reference: the Stacks project, Algebra, Lemma 10.112.7 (Tag 00ON); S. Lichtenstein, "Néron
models", Stanford seminar notes, 2011, proof 2.2.6 of Proposition 2.2.4, pp. 8–9.
-/

@[expose] public section

open IsLocalRing CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]

/-- **Dimension formula for flat morphisms.** Let `f : X ⟶ Y` be flat and `x` a point of `X` with
noetherian local rings at `x` and `f x`. Then
`dim 𝒪_{X,x} = dim 𝒪_{Y,f x} + dim 𝒪_{X,x} / m_{f x} 𝒪_{X,x}`, where `𝒪_{X,x} / m_{f x} 𝒪_{X,x}`
is the local ring of the fibre over `f x` at `x`. -/
theorem ringKrullDim_stalk_eq_add_of_flat (x : X) [IsNoetherianRing (Y.presheaf.stalk (f x))]
    [IsNoetherianRing (X.presheaf.stalk x)] :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) +
      ringKrullDim (X.presheaf.stalk x ⧸
        (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have : Algebra.HasGoingDown (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Algebra.HasGoingDown.of_flat
  have hl : IsLocalHom (f.stalkMap x).hom := inferInstance
  have hc : (maximalIdeal (X.presheaf.stalk x)).comap (f.stalkMap x).hom =
      maximalIdeal (Y.presheaf.stalk (f x)) :=
    ((IsLocalRing.local_hom_tfae (f.stalkMap x).hom).out 1 5).mp hl
  have : (maximalIdeal (X.presheaf.stalk x)).LiesOver (maximalIdeal (Y.presheaf.stalk (f x))) :=
    ⟨hc.symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal (Y.presheaf.stalk (f x))) (maximalIdeal (X.presheaf.stalk x))
  set I := (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom
  have hI : I ≤ maximalIdeal (X.presheaf.stalk x) :=
    ((IsLocalRing.local_hom_tfae (f.stalkMap x).hom).out 1 3).mp hl
  have : Nontrivial (X.presheaf.stalk x ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hI)
  have : IsLocalRing (X.presheaf.stalk x ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hq : Ideal.map (Ideal.Quotient.mk ((maximalIdeal (Y.presheaf.stalk (f x))).map
      (f.stalkMap x).hom)) (maximalIdeal (X.presheaf.stalk x)) = maximalIdeal _ :=
    IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.map_of_surjective_of_ker_le
      Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hI))
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h, ← hq]
  rfl

omit [Flat f] in
/-- For any morphism `f : X ⟶ Y` and `x : X`, the local ring `𝒪_{X,x} / m_{f x} 𝒪_{X,x}` of the
fibre over `f x` at `x` has dimension `0` if and only if `x` is a generic point of the fibre: no
other point of the fibre generizes to `x`. -/
theorem ringKrullDim_stalk_quotient_eq_zero_iff (x : X) :
    ringKrullDim (X.presheaf.stalk x ⧸
        (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) = 0 ↔
      ∀ y, y ⤳ x → f y = f x → y = x := by
  set I := (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom
  have hl : IsLocalHom (f.stalkMap x).hom := inferInstance
  have hI : I ≤ maximalIdeal (X.presheaf.stalk x) :=
    ((IsLocalRing.local_hom_tfae (f.stalkMap x).hom).out 1 3).mp hl
  have : Nontrivial (X.presheaf.stalk x ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hI)
  have hinjX := (X.fromSpecStalk x).isEmbedding.injective
  have hinjY := (Y.fromSpecStalk (f x)).isEmbedding.injective
  -- the image of a point `Q` of `Spec 𝒪_{X,x}` lies over `f x` iff `Q` contains `I`
  have key : ∀ Q : Spec (X.presheaf.stalk x), f (X.fromSpecStalk x Q) = f x ↔ I ≤ Q.asIdeal := by
    intro Q
    have hc : f (X.fromSpecStalk x Q) =
        Y.fromSpecStalk (f x) (Spec.map (f.stalkMap x) Q) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.Hom.comp_apply]
    have hcp : Y.fromSpecStalk (f x) (IsLocalRing.closedPoint _) = f x :=
      Scheme.fromSpecStalk_closedPoint
    rw [hc]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg PrimeSpectrum.asIdeal (hinjY (h.trans hcp.symm))
      change Q.asIdeal.comap (f.stalkMap x).hom = maximalIdeal _ at h'
      exact Ideal.map_le_iff_le_comap.mpr h'.ge
    · have : (Q.asIdeal).IsPrime := Q.isPrime
      have hQ : Spec.map (f.stalkMap x) Q = IsLocalRing.closedPoint _ :=
        PrimeSpectrum.ext ((maximalIdeal.isMaximal _).eq_of_le
          (Ideal.comap_isPrime (f.stalkMap x).hom Q.asIdeal).ne_top
          (Ideal.map_le_iff_le_comap.mp h)).symm
      rw [hQ, hcp]
  have hdim : ringKrullDim (X.presheaf.stalk x ⧸ I) = 0 ↔
      Ring.KrullDimLE 0 (X.presheaf.stalk x ⧸ I) := by
    rw [Ring.krullDimLE_iff]
    exact ⟨le_of_eq, fun h ↦ le_antisymm h ringKrullDim_nonneg_of_nontrivial⟩
  rw [hdim, Ring.krullDimLE_zero_iff]
  refine ⟨fun H y hy hfy ↦ ?_, fun H P hP ↦ ?_⟩
  · obtain ⟨Q, rfl⟩ : y ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]; exact hy
    have : (Q.asIdeal).IsPrime := Q.isPrime
    have hIQ := (key Q).mp hfy
    have hP : (Q.asIdeal.map (Ideal.Quotient.mk I)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hIQ)
    have hmax := H _ hP
    have hQ : Q.asIdeal.IsMaximal := by
      have := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective (K := Q.asIdeal.map (Ideal.Quotient.mk I))
      rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr hIQ] at this
    have : Q = IsLocalRing.closedPoint _ :=
      PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hQ)
    rw [this, Scheme.fromSpecStalk_closedPoint]
  · let Q : Spec (X.presheaf.stalk x) := ⟨P.comap (Ideal.Quotient.mk I), Ideal.comap_isPrime _ _⟩
    have hIQ : I ≤ Q.asIdeal := fun a ha ↦ by
      change Ideal.Quotient.mk I a ∈ P
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact P.zero_mem
    have hy0 : X.fromSpecStalk x Q ⤳ x := by
      have : X.fromSpecStalk x Q ∈ Set.range (X.fromSpecStalk x) := ⟨Q, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    have hy := H _ hy0 ((key Q).mpr hIQ)
    have hQ := congrArg PrimeSpectrum.asIdeal
      (hinjX (hy.trans (Scheme.fromSpecStalk_closedPoint (x := x)).symm))
    have hQmax : Q.asIdeal.IsMaximal := hQ ▸ maximalIdeal.isMaximal _
    have := Ideal.IsMaximal.map_of_surjective_of_ker_le (m := Q.asIdeal)
      (Ideal.Quotient.mk_surjective (I := I)) (by rw [Ideal.mk_ker]; exact hIQ)
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at this

section Dedekind

variable {R : CommRingCat.{u}} [IsDedekindDomain R] (g : X ⟶ Spec R) [Flat g]
  [LocallyOfFiniteType g]

omit [Flat g] [LocallyOfFiniteType g] in
/-- The local ring of `Spec R`, for a Dedekind domain `R`, at a nonzero prime has dimension `1`. -/
lemma ringKrullDim_stalk_Spec_eq_one_of_isDedekindDomain {p : Spec R} (hp : p.asIdeal ≠ ⊥) :
    ringKrullDim ((Spec R).presheaf.stalk p) = 1 := by
  have hpr := p.isPrime
  let _ := StructureSheaf.stalkAlgebra R p
  have := StructureSheaf.IsLocalization.to_stalk R p
  have hd : ringKrullDim ((Spec R).presheaf.stalk p) = p.asIdeal.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal
      ((Spec.structureSheaf R).presheaf.stalk p)
  rw [hd]
  have hle : (p.asIdeal.height : WithBot ℕ∞) ≤ 1 :=
    (Ideal.height_le_ringKrullDim_of_ne_top hpr.ne_top).trans (Ring.krullDimLE_iff.mp inferInstance)
  have hne : p.asIdeal.height ≠ 0 := fun h ↦ hp (by
    have hmin := Ideal.height_eq_zero_iff.mp h
    exact le_bot_iff.mp (hmin.2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le))
  have hle' : p.asIdeal.height ≤ 1 := by exact_mod_cast hle
  exact_mod_cast le_antisymm hle' (Order.one_le_iff_ne_zero.mpr hne)

/-- **Points over a closed point of a Dedekind base.** Let `R` be a Dedekind domain,
`g : X ⟶ Spec R` flat and locally of finite type, and `x` a point over a nonzero prime of `R` (a
closed point other than the generic point). Then `dim 𝒪_{X,x} = 1 + dim 𝒪_{X,x} / m_{g x} 𝒪_{X,x}`,
the second term being the dimension of the local ring of the fibre at `x`. -/
theorem ringKrullDim_stalk_eq_one_add_of_isDedekindDomain (x : X) (hx : (g x).asIdeal ≠ ⊥) :
    ringKrullDim (X.presheaf.stalk x) = 1 + ringKrullDim (X.presheaf.stalk x ⧸
      (maximalIdeal ((Spec R).presheaf.stalk (g x))).map (g.stalkMap x).hom) := by
  have := LocallyOfFiniteType.isLocallyNoetherian g
  rw [ringKrullDim_stalk_eq_add_of_flat g x, ringKrullDim_stalk_Spec_eq_one_of_isDedekindDomain hx]

omit [IsDedekindDomain R] [Flat g] [LocallyOfFiniteType g] in
private lemma ringKrullDim_stalk_quotient_nonneg (x : X) :
    0 ≤ ringKrullDim (X.presheaf.stalk x ⧸
      (maximalIdeal ((Spec R).presheaf.stalk (g x))).map (g.stalkMap x).hom) := by
  have hl : IsLocalHom (g.stalkMap x).hom := inferInstance
  have hI := ((IsLocalRing.local_hom_tfae (g.stalkMap x).hom).out 1 3).mp hl
  have : Nontrivial (X.presheaf.stalk x ⧸
      (maximalIdeal ((Spec R).presheaf.stalk (g x))).map (g.stalkMap x).hom) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hI)
  exact ringKrullDim_nonneg_of_nontrivial

/-- With `g` and `x` as in `ringKrullDim_stalk_eq_one_add_of_isDedekindDomain`, the point `x` has
codimension `1` (`dim 𝒪_{X,x} = 1`) if and only if it is a generic point of the fibre over `g x`:
no other point of the fibre generizes to `x`. -/
theorem ringKrullDim_stalk_eq_one_iff_of_isDedekindDomain (x : X) (hx : (g x).asIdeal ≠ ⊥) :
    ringKrullDim (X.presheaf.stalk x) = 1 ↔ ∀ y, y ⤳ x → g y = g x → y = x := by
  rw [← ringKrullDim_stalk_quotient_eq_zero_iff,
    ringKrullDim_stalk_eq_one_add_of_isDedekindDomain g x hx]
  have h0 := ringKrullDim_stalk_quotient_nonneg g x
  generalize ringKrullDim (X.presheaf.stalk x ⧸
    (maximalIdeal ((Spec R).presheaf.stalk (g x))).map (g.stalkMap x).hom) = d at h0 ⊢
  lift d to ℕ∞ using (ne_bot_of_le_ne_bot WithBot.zero_ne_bot h0)
  norm_cast
  induction d using ENat.recTopCoe with
  | top => simp
  | coe n => norm_cast; omega

/-- **Codimension-one points over a Dedekind base.** Let `R` be a Dedekind domain and
`g : X ⟶ Spec R` flat and locally of finite type. A point `x` of codimension at most `1`
(`dim 𝒪_{X,x} ≤ 1`) lies either over the generic point of `Spec R` or is a generic point of the
fibre over the closed point `g x`. -/
theorem eq_bot_or_of_ringKrullDim_stalk_le_one_of_isDedekindDomain (x : X)
    (h : ringKrullDim (X.presheaf.stalk x) ≤ 1) :
    (g x).asIdeal = ⊥ ∨ ∀ y, y ⤳ x → g y = g x → y = x := by
  by_cases hx : (g x).asIdeal = ⊥
  · exact Or.inl hx
  refine Or.inr ((ringKrullDim_stalk_quotient_eq_zero_iff g x).mp ?_)
  rw [ringKrullDim_stalk_eq_one_add_of_isDedekindDomain g x hx] at h
  have h0 := ringKrullDim_stalk_quotient_nonneg g x
  generalize ringKrullDim (X.presheaf.stalk x ⧸
    (maximalIdeal ((Spec R).presheaf.stalk (g x))).map (g.stalkMap x).hom) = d at h0 h ⊢
  lift d to ℕ∞ using (ne_bot_of_le_ne_bot WithBot.zero_ne_bot h0)
  norm_cast at h ⊢
  induction d using ENat.recTopCoe with
  | top => simp at h
  | coe n => norm_cast at h ⊢; omega

/-- **Codimension-one points over a Dedekind base.** Let `R` be a Dedekind domain and
`g : X ⟶ Spec R` flat and locally of finite type. For a point `x` over a nonzero prime of `R` (a
closed point other than the generic point),
`dim 𝒪_{X,x} = 1 + dim 𝒪_{X,x} / m_{g x} 𝒪_{X,x}`, where `𝒪_{X,x} / m_{g x} 𝒪_{X,x}` is the local
ring of the fibre at `x`; hence `x` has codimension `1` if and only if it is a generic point of the
fibre over `g x` (no other point of that fibre generizes to `x`). Every point of codimension at
most `1` lies either over the generic point of `Spec R` or is a generic point of a closed fibre. -/
theorem ringKrullDim_stalk_of_flat_of_isDedekindDomain :
    (∀ x : X, (g x).asIdeal ≠ ⊥ →
      ringKrullDim (X.presheaf.stalk x) = 1 + ringKrullDim (X.presheaf.stalk x ⧸
        (maximalIdeal ((Spec R).presheaf.stalk (g x))).map (g.stalkMap x).hom) ∧
      (ringKrullDim (X.presheaf.stalk x) = 1 ↔ ∀ y, y ⤳ x → g y = g x → y = x)) ∧
    ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 →
      (g x).asIdeal = ⊥ ∨ ∀ y, y ⤳ x → g y = g x → y = x :=
  ⟨fun x hx ↦ ⟨ringKrullDim_stalk_eq_one_add_of_isDedekindDomain g x hx,
      ringKrullDim_stalk_eq_one_iff_of_isDedekindDomain g x hx⟩,
    fun x h ↦ eq_bot_or_of_ringKrullDim_stalk_le_one_of_isDedekindDomain g x h⟩

end Dedekind

end AlgebraicGeometry
