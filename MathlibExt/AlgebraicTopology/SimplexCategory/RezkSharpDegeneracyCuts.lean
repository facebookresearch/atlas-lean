/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
-- Original retained-cut data and the actual ordinal epimorphism proof.
module
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open CategoryTheory
open scoped Simplicial

namespace SimplexCategory.RezkSharpDegeneracy

/-- Collapse every edge outside T; retain exactly the ordered cuts in T.
The value at j counts retained cuts strictly before that vertex. -/
def cutQuotient {n : ℕ} (T : Finset (Fin n)) : ⦋n⦌ ⟶ ⦋T.card⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun j =>
        ⟨(T.filter (fun i => i.val < j.val)).card,
          Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))⟩
      monotone' := by
        intro j k hjk
        change (T.filter (fun i => i.val < j.val)).card ≤
          (T.filter (fun i => i.val < k.val)).card
        apply Finset.card_le_card
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiT, hij⟩
        exact Finset.mem_filter.mpr
          ⟨hiT, lt_of_lt_of_le hij (show j.val ≤ k.val from hjk)⟩ }

/-- The surviving cuts of an ordinal map; for a surjection these recover its
original subset of the n edges. No surjectivity is assumed here. -/
def cutPositions {n k : ℕ} (σ : ⦋n⦌ ⟶ ⦋k⦌) : Finset (Fin n) :=
  Finset.univ.filter fun i => σ.toOrderHom i.castSucc < σ.toOrderHom i.succ

private theorem ordered_prefix_card {n : ℕ} (T : Finset (Fin n)) (j : Fin T.card) :
    (T.filter (fun i => i ≤ T.orderEmbOfFin rfl j)).card = j.val + 1 := by
  let e : Fin T.card ↪o Fin n := T.orderEmbOfFin rfl
  have hT : T = (Finset.univ : Finset (Fin T.card)).map e.toEmbedding :=
    (T.map_orderEmbOfFin_univ rfl).symm
  have hfilter : T.filter (fun i => i ≤ e j) =
      ((Finset.univ : Finset (Fin T.card)).filter (fun i => i ≤ j)).map
        e.toEmbedding := by
    calc
      T.filter (fun i => i ≤ e j) =
          ((Finset.univ : Finset (Fin T.card)).map e.toEmbedding).filter
            (fun i => i ≤ e j) :=
        congrArg (fun A : Finset (Fin n) => A.filter (fun i => i ≤ e j)) hT
      _ = ((Finset.univ : Finset (Fin T.card)).filter
          (fun i => e i ≤ e j)).map e.toEmbedding := Finset.filter_map
      _ = _ := by
        congr 1
        apply Finset.filter_congr
        intro i hi
        exact e.le_iff_le
  have hIic : (Finset.univ : Finset (Fin T.card)).filter (fun i => i ≤ j) =
      Finset.Iic j := by
    ext i
    simp
  change (T.filter (fun i => i ≤ e j)).card = j.val + 1
  calc
    _ = ((Finset.univ : Finset (Fin T.card)).filter (fun i => i ≤ j)).card := by
      rw [hfilter, Finset.card_map]
    _ = j.val + 1 := by
      rw [hIic]
      exact Fin.card_Iic j

/-- The constructed quotient is genuinely epi, with preimages chosen from
the ordered retained cuts. This also handles the empty cut set. -/
theorem cutQuotient_epi {n : ℕ} (T : Finset (Fin n)) : Epi (cutQuotient T) := by
  apply (SimplexCategory.epi_iff_surjective (f := cutQuotient T)).mpr
  intro y
  refine Fin.cases ?_ ?_ y
  · refine ⟨0, ?_⟩
    apply Fin.ext
    change (T.filter (fun i => i.val < (0 : Fin (n + 1)).val)).card = 0
    simp
  · intro j
    refine ⟨(T.orderEmbOfFin rfl j).succ, ?_⟩
    apply Fin.ext
    change (T.filter (fun i => i.val < (T.orderEmbOfFin rfl j).val + 1)).card =
      j.val + 1
    simpa only [Nat.lt_succ_iff, Fin.le_def] using ordered_prefix_card T j

/-- The original retained cut set is recovered from the constructed quotient. -/
theorem cutPositions_cutQuotient {n : ℕ} (T : Finset (Fin n)) :
    cutPositions (cutQuotient T) = T := by
  ext i
  have hcard : (T.filter (fun j => j < i)).card <
      (T.filter (fun j => j ≤ i)).card ↔ i ∈ T := by
    by_cases hi : i ∈ T
    · have hprefix : T.filter (fun j => j ≤ i) =
          insert i (T.filter (fun j => j < i)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hjT, hji⟩
          rcases lt_or_eq_of_le hji with hlt | heq
          · exact Or.inr ⟨hjT, hlt⟩
          · exact Or.inl heq
        · rintro (heq | ⟨hjT, hlt⟩)
          · subst j
            exact ⟨hi, le_rfl⟩
          · exact ⟨hjT, le_of_lt hlt⟩
      have hnot : i ∉ T.filter (fun j => j < i) := by simp
      rw [hprefix, Finset.card_insert_of_notMem hnot]
      simp [hi]
    · have hprefix : T.filter (fun j => j ≤ i) =
          T.filter (fun j => j < i) := by
        ext j
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hjT, hji⟩
          rcases lt_or_eq_of_le hji with hlt | heq
          · exact ⟨hjT, hlt⟩
          · subst j
            exact (hi hjT).elim
        · rintro ⟨hjT, hlt⟩
          exact ⟨hjT, le_of_lt hlt⟩
      rw [hprefix]
      simp [hi]
  simp only [cutPositions, Finset.mem_filter, Finset.mem_univ, true_and]
  change (T.filter (fun j => j.val < i.val)).card <
    (T.filter (fun j => j.val < i.val + 1)).card ↔ i ∈ T
  simpa only [Fin.lt_def, Fin.le_def, Nat.lt_succ_iff] using hcard

private theorem epi_zero_val {n k : ℕ} (σ : ⦋n⦌ ⟶ ⦋k⦌) [Epi σ] :
    (σ.toOrderHom 0).val = 0 := by
  obtain ⟨j, hj⟩ := (SimplexCategory.epi_iff_surjective (f := σ)).mp inferInstance 0
  have hle := σ.toOrderHom.monotone (Fin.zero_le j)
  rw [hj] at hle
  exact Nat.eq_zero_of_le_zero hle

private theorem epi_last_val {n k : ℕ} (σ : ⦋n⦌ ⟶ ⦋k⦌) [Epi σ] :
    (σ.toOrderHom (Fin.last n)).val = k := by
  obtain ⟨j, hj⟩ :=
    (SimplexCategory.epi_iff_surjective (f := σ)).mp inferInstance (Fin.last k)
  have hle := σ.toOrderHom.monotone (Fin.le_last j)
  rw [hj] at hle
  have heq : σ.toOrderHom (Fin.last n) = Fin.last k :=
    le_antisymm (Fin.le_last _) hle
  exact congrArg Fin.val heq

private theorem epi_step_bound {n k : ℕ} (σ : ⦋n⦌ ⟶ ⦋k⦌) [Epi σ]
    (i : Fin n) : (σ.toOrderHom i.succ).val ≤
      (σ.toOrderHom i.castSucc).val + 1 := by
  by_contra h
  have hgap : (σ.toOrderHom i.castSucc).val + 1 <
      (σ.toOrderHom i.succ).val := Nat.lt_of_not_ge h
  let y : Fin (k + 1) :=
    ⟨(σ.toOrderHom i.castSucc).val + 1,
      lt_trans hgap (σ.toOrderHom i.succ).isLt⟩
  obtain ⟨j, hj⟩ := (SimplexCategory.epi_iff_surjective (f := σ)).mp inferInstance y
  by_cases hji : j.val ≤ i.val
  · have hle : (σ.toOrderHom j).val ≤ (σ.toOrderHom i.castSucc).val :=
      σ.toOrderHom.monotone (show j ≤ i.castSucc from hji)
    rw [hj] at hle
    exact (Nat.not_succ_le_self _) (by simpa only [y] using hle)
  · have hij : i.succ ≤ j := by
      change i.val + 1 ≤ j.val
      exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hji)
    have hle : (σ.toOrderHom i.succ).val ≤ (σ.toOrderHom j).val :=
      σ.toOrderHom.monotone hij
    rw [hj] at hle
    exact (not_le_of_gt hgap) (by simpa only [y] using hle)

private theorem epi_step_eq {n k : ℕ} (σ : ⦋n⦌ ⟶ ⦋k⦌) [Epi σ]
    (i : Fin n) : (σ.toOrderHom i.succ).val =
      (σ.toOrderHom i.castSucc).val + (if i ∈ cutPositions σ then 1 else 0) := by
  by_cases hi : i ∈ cutPositions σ
  · have hrise : σ.toOrderHom i.castSucc < σ.toOrderHom i.succ := by
      simpa only [cutPositions, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    have hlow : (σ.toOrderHom i.castSucc).val + 1 ≤
        (σ.toOrderHom i.succ).val := Nat.succ_le_of_lt hrise
    have heq := le_antisymm (epi_step_bound σ i) hlow
    simpa only [ite_eq_left hi] using heq
  · have hn : ¬ σ.toOrderHom i.castSucc < σ.toOrderHom i.succ := by
      simpa only [cutPositions, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    have heq : σ.toOrderHom i.succ = σ.toOrderHom i.castSucc :=
      le_antisymm (le_of_not_gt hn)
        (σ.toOrderHom.monotone (show i.castSucc ≤ i.succ from Nat.le_succ i.val))
    simpa only [ite_eq_right hi, Nat.add_zero] using congrArg Fin.val heq

private theorem epi_values_eq_of_same_cuts {n k l : ℕ}
    (σ : ⦋n⦌ ⟶ ⦋k⦌) (τ : ⦋n⦌ ⟶ ⦋l⦌) [Epi σ] [Epi τ]
    (hcuts : cutPositions σ = cutPositions τ) (j : Fin (n + 1)) :
    (σ.toOrderHom j).val = (τ.toOrderHom j).val := by
  refine Fin.induction ?_ ?_ j
  · rw [epi_zero_val σ, epi_zero_val τ]
  · intro i hi
    rw [epi_step_eq σ i, epi_step_eq τ i, hcuts, hi]

/-- The quotient reconstructed from an arbitrary epi has exactly the original
vertex values, without replacing that original morphism by an outcome. -/
theorem cutQuotient_cutPositions_values {n k : ℕ}
    (σ : ⦋n⦌ ⟶ ⦋k⦌) [Epi σ] (j : Fin (n + 1)) :
    ((cutQuotient (cutPositions σ)).toOrderHom j).val = (σ.toOrderHom j).val := by
  let _ : Epi (cutQuotient (cutPositions σ)) := cutQuotient_epi _
  exact epi_values_eq_of_same_cuts (cutQuotient (cutPositions σ)) σ
    (cutPositions_cutQuotient _) j

/-- An original epi to [k] has exactly k retained edge cuts. -/
theorem card_cutPositions {n k : ℕ} (σ : ⦋n⦌ ⟶ ⦋k⦌) [Epi σ] :
    (cutPositions σ).card = k := by
  let _ : Epi (cutQuotient (cutPositions σ)) := cutQuotient_epi _
  have h := cutQuotient_cutPositions_values σ (Fin.last n)
  rw [epi_last_val (cutQuotient (cutPositions σ)), epi_last_val σ] at h
  exact h

/-- Reconstruct the same original epi, with the actual cardinality transport
on its codomain and the original ordinal morphism retained on the right. -/
theorem cutQuotient_cutPositions {n k : ℕ}
    (σ : ⦋n⦌ ⟶ ⦋k⦌) [Epi σ] :
    cutQuotient (cutPositions σ) ≫
      eqToHom (congrArg SimplexCategory.mk (card_cutPositions σ)) = σ := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  apply Fin.ext
  rw [SimplexCategory.comp_toOrderHom, SimplexCategory.eqToHom_toOrderHom]
  change ((cutQuotient (cutPositions σ)).toOrderHom j).val = (σ.toOrderHom j).val
  exact cutQuotient_cutPositions_values σ j

end SimplexCategory.RezkSharpDegeneracy
