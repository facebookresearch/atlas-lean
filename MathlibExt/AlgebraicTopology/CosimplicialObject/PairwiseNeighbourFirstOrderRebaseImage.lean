/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderRebase

/-!
# The image of first-order pairwise-neighbour rebasing

A target displacement lies in the image exactly when its nonzero coefficients occur
at image vertices and, if vertex zero is not an image vertex, the coefficients sum to
zero separately in each direction. The scalar part is unrestricted.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped BigOperators

namespace PairwiseNeighbour

universe u v

variable (R : Type u) [CommRing R] (ι : Type v) {K L : SimplexCategory}

/-- A displacement is supported at image vertices, with zero sum in each direction if
vertex zero is omitted. Only nonzero vertices carry displacement coordinates. -/
def RebaseImageCondition (θ : K ⟶ L) (y : (Fin L.len × ι) →₀ R) : Prop :=
  (∀ b : Fin L.len, ∀ i : ι, b.succ ∉ Set.range θ.toOrderHom → y (b, i) = 0) ∧
    (0 ∉ Set.range θ.toOrderHom → ∀ i : ι, ∑ b : Fin L.len, y (b, i) = 0)

private theorem vertex_coefficient [DecidableEq ι] (v : Fin (L.len + 1))
    (b : Fin L.len) (j i : ι) : displacementVector R ι L v j (b, i) =
      if v = b.succ ∧ j = i then 1 else 0 := by
  rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨c, rfl⟩
  · simp [Ne.symm (Fin.succ_ne_zero b)]
  · simp [Finsupp.single_apply, Prod.mk.injEq]

private theorem sum_single_label [DecidableEq ι] (c : Fin L.len) (j i : ι) (a : R) :
    (∑ b : Fin L.len, Finsupp.single (c, j) a (b, i)) = if j = i then a else 0 := by
  rw [Finset.sum_eq_single c]
  · simp [Finsupp.single_apply]
  · intro b _ hb
    simp [Prod.mk.injEq, Ne.symm hb]
  · simp

private theorem sum_vertex_label [DecidableEq ι] {v : Fin (L.len + 1)} (hv : v ≠ 0)
    (j i : ι) : (∑ b : Fin L.len, displacementVector R ι L v j (b, i)) =
      if j = i then 1 else 0 := by
  rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨c, rfl⟩
  · exact (hv rfl).elim
  · exact sum_single_label R ι c j i 1

private theorem base_correction_coefficient (v : Fin (L.len + 1))
    (y : (Fin L.len × ι) →₀ R) (b : Fin L.len) (i : ι) :
    (Finsupp.linearCombination R
      (fun p : Fin L.len × ι ↦ displacementVector R ι L v p.2) y) (b, i) =
        if v = b.succ then ∑ c : Fin L.len, y (c, i) else 0 := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, Finset.sum_add_distrib, hx, hy]
    split <;> simp_all
  | single p a =>
    obtain ⟨c, j⟩ := p
    rw [Finsupp.linearCombination_single, Finsupp.smul_apply, vertex_coefficient,
      sum_single_label]
    by_cases hv : v = b.succ <;> by_cases hi : j = i <;> simp [hv, hi, smul_eq_mul]

/-- The image of the actual linear rebase consists exactly of displacements supported on
image vertices and, if vertex zero is omitted, summing to zero in every direction. -/
theorem mem_range_rebaseLinear_iff (θ : K ⟶ L) (y : (Fin L.len × ι) →₀ R) :
    y ∈ LinearMap.range (rebaseLinear R ι θ) ↔ RebaseImageCondition R ι θ y := by
  classical
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => simp [RebaseImageCondition]
    | add x y hx hy =>
      rw [map_add]
      exact ⟨fun b i h ↦ by rw [Finsupp.add_apply, hx.1 b i h, hy.1 b i h, add_zero],
        fun h i ↦ by
          simp only [Finsupp.add_apply, Finset.sum_add_distrib, hx.2 h i, hy.2 h i, add_zero]⟩
    | single p a =>
      obtain ⟨c, j⟩ := p
      change RebaseImageCondition R ι θ
        (Finsupp.linearCombination R (fun p : Fin K.len × ι ↦
          displacementVector R ι L (θ.toOrderHom p.1.succ) p.2 -
            displacementVector R ι L (θ.toOrderHom 0) p.2) (Finsupp.single (c, j) a))
      rw [Finsupp.linearCombination_single]
      constructor
      · intro b i hb
        have h (v : Fin (K.len + 1)) : θ.toOrderHom v ≠ b.succ := fun he ↦ hb ⟨v, he⟩
        simp [Finsupp.smul_apply, Finsupp.sub_apply, vertex_coefficient, h]
      · intro h i
        have hn (v : Fin (K.len + 1)) : θ.toOrderHom v ≠ 0 := fun he ↦ h ⟨v, he⟩
        simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, mul_sub,
          ← Finset.mul_sum, Finset.sum_sub_distrib, sum_vertex_label R ι (hn _), sub_self]
  · rintro ⟨hsupport, hsum⟩
    let generators := fun p : Fin L.len × ι ↦
      displacementVector R ι L p.1.succ p.2 - displacementVector R ι L (θ.toOrderHom 0) p.2
    have hcomb : Finsupp.linearCombination R generators y ∈
        LinearMap.range (rebaseLinear R ι θ) := by
      let sourceVector (p : Fin L.len × ι) :=
        if hp : p.1.succ ∈ Set.range θ.toOrderHom then
          displacementVector R ι K hp.choose p.2
        else 0
      refine ⟨Finsupp.linearCombination R sourceVector y, ?_⟩
      rw [Finsupp.apply_linearCombination]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      apply Finset.sum_congr rfl
      rintro ⟨b, i⟩ hb
      have himage : b.succ ∈ Set.range θ.toOrderHom := by
        by_contra hn
        exact (Finsupp.mem_support_iff.mp hb) (hsupport b i hn)
      simp only [Function.comp_apply, sourceVector, dite_eq_left himage, generators,
        rebaseLinear_displacementVector, himage.choose_spec]
    have hidentity : Finsupp.linearCombination R
        (fun p : Fin L.len × ι ↦ displacementVector R ι L p.1.succ p.2) = LinearMap.id := by
      apply Finsupp.lhom_ext
      rintro ⟨b, i⟩ a
      simp [Finsupp.smul_single]
    have hbase : Finsupp.linearCombination R
        (fun p : Fin L.len × ι ↦ displacementVector R ι L (θ.toOrderHom 0) p.2) y = 0 := by
      ext ⟨b, i⟩
      rw [base_correction_coefficient]
      split
      · rename_i h
        have hn : 0 ∉ Set.range θ.toOrderHom := by
          rintro ⟨v, hv⟩
          have hle := θ.toOrderHom.monotone (Fin.zero_le v)
          rw [h, hv] at hle
          exact (Fin.succ_ne_zero b) (le_antisymm hle (Fin.zero_le _))
        exact hsum hn i
      · rfl
    have hsub : Finsupp.linearCombination R generators y =
        Finsupp.linearCombination R
            (fun p : Fin L.len × ι ↦ displacementVector R ι L p.1.succ p.2) y -
          (Finsupp.linearCombination R
            (fun p : Fin L.len × ι ↦ displacementVector R ι L (θ.toOrderHom 0) p.2)) y := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, generators, smul_sub,
        Finset.sum_sub_distrib]
    rwa [hsub, hidentity, LinearMap.id_apply, hbase, sub_zero] at hcomb

/-- An element is in the image of the actual order-one quotient rebase precisely when its
square-zero component satisfies the support and zero-sum equations. Its scalar is unrestricted. -/
theorem mem_range_firstOrderReindex_iff (θ : K ⟶ L) (y : TruncatedCoordinateRing R ι 1 L) :
    y ∈ Set.range (truncatedReindex (ι := ι) R 1 θ) ↔
      RebaseImageCondition R ι θ (firstOrderSquareZeroEquiv R ι L y).snd := by
  rw [← mem_range_rebaseLinear_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (firstOrderSquareZeroEquiv_reindex_snd R ι θ x).symm⟩
  · rintro ⟨d, hd⟩
    refine ⟨(firstOrderSquareZeroEquiv R ι K).symm
      (TrivSqZeroExt.inl (firstOrderSquareZeroEquiv R ι L y).fst + TrivSqZeroExt.inr d), ?_⟩
    apply (firstOrderSquareZeroEquiv R ι L).injective
    apply TrivSqZeroExt.ext
    · rw [firstOrderSquareZeroEquiv_reindex_fst, AlgEquiv.apply_symm_apply,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    · rw [firstOrderSquareZeroEquiv_reindex_snd, AlgEquiv.apply_symm_apply,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      exact hd

end PairwiseNeighbour
