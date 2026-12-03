/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite residue fields in finite extensions of discrete valuation rings

Let `O` be a discrete valuation ring with fraction field `K` and residue field `k`, and `O'` a
local domain with an injective local homomorphism `O → O'`, that is, one whose maximal ideal meets
`O` in the maximal ideal of `O`. Finitely many elements of `O'` whose residues are linearly
independent over `k` are linearly independent over `O`
(`IsDiscreteValuationRing.linearIndependent_of_residue`). Hence, when `O'` embeds in a finite
extension `K'` of `K` compatibly with `O → K → K'`, the residue field of `O'` is finite when `k`
is (`IsDiscreteValuationRing.finite_residueField_of_finiteDimensional`). Unlike Mathlib's
`Ideal.inertiaDeg_le_finrank`, `O'` need not be finite over `O`.
-/

@[expose] public section

set_option autoImplicit false

open IsLocalRing

/-- Let `O` be a discrete valuation ring with residue field `k`, and `O'` a local domain with an
injective local ring homomorphism `algebraMap O O'`. If `x : ι → O'`, with `ι` finite, has residues
`residue O' (x i)` linearly independent over `k` (for the `k`-module structure of the residue field
of `O'` induced by `O → O'`), then `x` is linearly independent over `O`. -/
theorem IsDiscreteValuationRing.linearIndependent_of_residue {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {O' : Type*} [CommRing O'] [IsDomain O']
    [IsLocalRing O'] [Algebra O O'] [IsLocalHom (algebraMap O O')]
    (hinj : Function.Injective (algebraMap O O')) {ι : Type*} [Finite ι] (x : ι → O')
    (hx : LinearIndependent (ResidueField O) fun i => residue O' (x i)) :
    LinearIndependent O x := by
  classical
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra hne
  push Not at hne
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range a)) :
    (Ideal.span (Set.range a)).IsPrincipal)
  have hg' : Ideal.span (Set.range a) = Ideal.span {g} := hg
  have hb : ∀ i, ∃ b : O, b * g = a i := fun i =>
    Ideal.mem_span_singleton'.mp (hg' ▸ Ideal.subset_span ⟨i, rfl⟩)
  choose b hb using hb
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hne
    exact hi (by rw [← hb i, mul_zero])
  obtain ⟨r, hr⟩ : ∃ r : ι → O, ∑ i, r i * a i = g := by
    have hgmem : g ∈ Ideal.span (Set.range a) := hg' ▸ Ideal.mem_span_singleton_self g
    rw [Ideal.span, Submodule.mem_span_range_iff_exists_fun] at hgmem
    obtain ⟨r, hr⟩ := hgmem
    exact ⟨r, by simpa [smul_eq_mul] using hr⟩
  have hsum1 : ∑ i, r i * b i = 1 := by
    apply mul_right_cancel₀ hg0
    rw [Finset.sum_mul, one_mul]
    conv_rhs => rw [← hr]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, hb]
  have hbx : ∑ i, b i • x i = 0 := by
    have h0 : algebraMap O O' g * ∑ i, b i • x i = 0 := by
      rw [Finset.mul_sum, ← ha]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hb i, Algebra.smul_def, Algebra.smul_def, map_mul]
      ring
    exact (mul_eq_zero.mp h0).resolve_left
      (fun h => hg0 (hinj (h.trans (map_zero _).symm)))
  have hres := Fintype.linearIndependent_iff.mp hx (fun i => residue O (b i)) (by
    have := congrArg (residue O') hbx
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    rfl)
  have hmem : ∑ i, r i * b i ∈ IsLocalRing.maximalIdeal O :=
    Submodule.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ ((IsLocalRing.residue_eq_zero_iff _).mp (hres i))
  rw [hsum1] at hmem
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr hmem)

/-- Let `O` be a discrete valuation ring with fraction field `K` and finite residue field, `K'` a
finite extension of `K`, and `O'` a local domain with an `O`-algebra structure and an injective
ring homomorphism `O' → K'` such that `O → O' → K'` equals `O → K → K'`. If the maximal ideal of
`O'` meets `O` in the maximal ideal of `O` (`(maximalIdeal O').comap (algebraMap O O') =
maximalIdeal O`), then the residue field of `O'` is finite. `O'` need not be finite over `O`. -/
theorem IsDiscreteValuationRing.finite_residueField_of_finiteDimensional {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (K : Type*) [Field K] [Algebra O K]
    [IsFractionRing O K] {K' : Type*} [Field K'] [Algebra K K'] [Algebra O K']
    [IsScalarTower O K K'] [FiniteDimensional K K'] {O' : Type*} [CommRing O'] [IsDomain O']
    [IsLocalRing O'] [Algebra O O'] [Algebra O' K'] [IsScalarTower O O' K']
    (hO' : Function.Injective (algebraMap O' K'))
    (hm : (IsLocalRing.maximalIdeal O').comap (algebraMap O O') = IsLocalRing.maximalIdeal O)
    [Finite (ResidueField O)] : Finite (ResidueField O') := by
  classical
  have : IsLocalHom (algebraMap O O') := ⟨fun a ha => by
    by_contra h
    have hmem : a ∈ (IsLocalRing.maximalIdeal O').comap (algebraMap O O') := by
      rw [hm]; exact h
    exact hmem ha⟩
  have hOK' : Function.Injective (algebraMap O K') := by
    rw [IsScalarTower.algebraMap_eq O K K']
    exact (algebraMap K K').injective.comp (IsFractionRing.injective O K)
  have hinj : Function.Injective (algebraMap O O') := by
    intro a b h
    apply hOK'
    rw [IsScalarTower.algebraMap_apply O O' K', h, ← IsScalarTower.algebraMap_apply]
  have hrank : Module.rank (ResidueField O) (ResidueField O') ≤ Module.finrank K K' := by
    refine rank_le fun s hs => ?_
    have hsurj : ∀ y : ResidueField O', ∃ x : O', residue O' x = y := residue_surjective
    choose x hx using hsurj
    have h1 : LinearIndependent O fun i : s => x i :=
      IsDiscreteValuationRing.linearIndependent_of_residue hinj _ (by simpa [hx] using hs)
    have h2 : LinearIndependent O fun i : s => algebraMap O' K' (x i) :=
      h1.map' (IsScalarTower.toAlgHom O O' K').toLinearMap
        (LinearMap.ker_eq_bot.mpr hO')
    have h3 := (LinearIndependent.iff_fractionRing O K).mp h2
    simpa using h3.fintype_card_le_finrank
  have : Module.Finite (ResidueField O) (ResidueField O') :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  exact Module.finite_of_finite (ResidueField O)
