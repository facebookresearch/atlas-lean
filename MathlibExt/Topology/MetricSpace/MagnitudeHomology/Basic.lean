/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Topology.MetricSpace.Defs

/-!
# The magnitude complex of a metric space

At each length, the chain group in degree `n` is free over the proper `n`-chains of that
length. The differential is the alternating sum of deletions of smooth interior points.

See K. Gomi, *Smoothness filtration of the magnitude complex*, arXiv:1809.06593v4,
Sections 2.1–2.2.
-/

public section

open CategoryTheory
open scoped BigOperators

namespace Metric

universe u

/-- The middle point lies strictly between the other two in the metric. -/
@[expose] def IsStrictlyBetween {X : Type u} [MetricSpace X] (a b c : X) : Prop :=
  a ≠ b ∧ b ≠ c ∧ dist a b + dist b c = dist a c

/-- The sum of the distances between successive vertices of a tuple. -/
@[expose] def chainLength {X : Type u} [MetricSpace X] {n : ℕ} (x : Fin (n + 1) → X) : ℝ :=
  ∑ i : Fin n, dist (x i.castSucc) (x i.succ)

/-- A proper chain of degree `n` and length `ℓ`: a tuple of `n + 1` vertices with
distinct consecutive vertices and total length `ℓ`. -/
abbrev ProperChain (X : Type u) [MetricSpace X] (n : ℕ) (ℓ : ℝ) :=
  {x : Fin (n + 1) → X // (∀ i : Fin n, x i.castSucc ≠ x i.succ) ∧ chainLength x = ℓ}

private theorem delete_edge {n : ℕ} (i k : Fin n) (h : k ≠ i) :
    (i.castSucc.succ.succAbove k.castSucc, i.castSucc.succ.succAbove k.succ) =
      ((i.succ.succAbove k).castSucc, (i.succ.succAbove k).succ) := by
  rcases lt_or_gt_of_ne h with h | h
  · have h₁ : k.castSucc ≤ i.castSucc := Fin.castSucc_le_castSucc_iff.mpr h.le
    have h₂ : k.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr h
    rw [Fin.succAbove_succ_of_le _ _ h₁, Fin.succAbove_succ_of_le _ _ h₂,
      Fin.succAbove_succ_of_le _ _ h.le, Fin.castSucc_succ]
  · have h₁ : i.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
    have h₂ : i.castSucc < k.succ := Fin.castSucc_lt_succ_iff.mpr h.le
    rw [Fin.succAbove_succ_of_lt _ _ h₁, Fin.succAbove_succ_of_lt _ _ h₂,
      Fin.succAbove_succ_of_lt _ _ h, Fin.castSucc_succ]

private theorem delete_edge_at {n : ℕ} (i : Fin n) :
    i.castSucc.succ.succAbove i.castSucc = i.castSucc.castSucc ∧
      i.castSucc.succ.succAbove i.succ = i.succ.succ := by
  exact ⟨Fin.succAbove_succ_self _, Fin.succAbove_succ_of_lt _ _ i.castSucc_lt_succ⟩

private theorem chainLength_removeNth {X : Type u} [MetricSpace X] {n : ℕ} (x : Fin (n + 2) → X) (i : Fin n) :
    chainLength (i.castSucc.succ.removeNth x) +
        (dist (x i.castSucc.castSucc) (x i.castSucc.succ) +
          dist (x i.castSucc.succ) (x i.succ.succ)) =
      chainLength x + dist (x i.castSucc.castSucc) (x i.succ.succ) := by
  classical
  unfold chainLength Fin.removeNth
  rw [Fin.sum_univ_succAbove _ i.succ]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [delete_edge_at, Fin.succAbove_succ_self, Fin.castSucc_succ]
  have hsum : ∑ k ∈ Finset.univ.erase i,
      dist (x (i.castSucc.succ.succAbove k.castSucc)) (x (i.castSucc.succ.succAbove k.succ)) =
      ∑ k ∈ Finset.univ.erase i,
        dist (x (i.succ.succAbove k).castSucc) (x (i.succ.succAbove k).succ) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact congrArg (fun p : Fin (n + 2) × Fin (n + 2) => dist (x p.1) (x p.2))
      (delete_edge i k (Finset.ne_of_mem_erase hk))
  rw [hsum]
  abel

private theorem chainLength_removeNth_le {X : Type u} [MetricSpace X]
    {n : ℕ} (x : Fin (n + 2) → X) (i : Fin n) :
    chainLength (i.castSucc.succ.removeNth x) ≤ chainLength x := by
  linarith [chainLength_removeNth x i,
    dist_triangle (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ)]

private theorem chainLength_removeNth_eq_iff {X : Type u} [MetricSpace X] {n : ℕ} {ℓ : ℝ}
    (x : ProperChain X (n + 1) ℓ) (i : Fin n) :
    chainLength (i.castSucc.succ.removeNth x.val) = ℓ ↔
      IsStrictlyBetween (x.val i.castSucc.castSucc) (x.val i.castSucc.succ) (x.val i.succ.succ) := by
  have hlen := chainLength_removeNth x.val i
  rw [x.property.2] at hlen
  refine ⟨fun h => ⟨x.property.1 i.castSucc, x.property.1 i.succ, by linarith⟩,
    fun h => ?_⟩
  linarith [h.2.2]

private theorem delete_proper {X : Type u} [MetricSpace X]
    {n : ℕ} {ℓ : ℝ} (x : ProperChain X (n + 1) ℓ) (i : Fin n)
    (h : IsStrictlyBetween (x.val i.castSucc.castSucc) (x.val i.castSucc.succ)
      (x.val i.succ.succ)) :
    ∀ k : Fin n, i.castSucc.succ.removeNth x.val k.castSucc ≠
      i.castSucc.succ.removeNth x.val k.succ := by
  intro k
  by_cases hk : k = i
  · subst k
    change x.val (i.castSucc.succ.succAbove i.castSucc) ≠ x.val (i.castSucc.succ.succAbove i.succ)
    rw [(delete_edge_at i).1, (delete_edge_at i).2]
    intro he
    have hp := dist_pos.mpr h.1
    have hq := dist_nonneg (x := x.val i.castSucc.succ) (y := x.val i.succ.succ)
    have heq := h.2.2
    rw [he] at hp heq
    rw [dist_self] at heq
    linarith
  · exact fun he => x.property.1 (i.succ.succAbove k) (by
      simpa only [Fin.removeNth] using
        ((congrArg (fun p : Fin (n + 2) × Fin (n + 2) => x.val p.1 = x.val p.2)
          (delete_edge i k hk)).mp he))


/-- Delete the smooth interior vertex at position `i + 1` from a proper chain.
The new chain has the same length. -/
@[expose] def ProperChain.delete {X : Type u} [MetricSpace X]
    {n : ℕ} {ℓ : ℝ} (x : ProperChain X (n + 1) ℓ) (i : Fin n)
    (h : IsStrictlyBetween (x.val i.castSucc.castSucc) (x.val i.castSucc.succ)
      (x.val i.succ.succ)) : ProperChain X n ℓ :=
  ⟨i.castSucc.succ.removeNth x.val, by exact ⟨delete_proper x i h,
      (chainLength_removeNth_eq_iff x i).2 h⟩⟩

/-- The tuple of a deleted face is obtained by skipping its interior vertex. -/
@[simp] theorem ProperChain.delete_val {X : Type u} [MetricSpace X]
    {n : ℕ} {ℓ : ℝ} (x : ProperChain X (n + 1) ℓ)
    (i : Fin n) (h : IsStrictlyBetween (x.val i.castSucc.castSucc) (x.val i.castSucc.succ)
      (x.val i.succ.succ)) :
    (x.delete i h).val = i.castSucc.succ.removeNth x.val :=
  rfl

private theorem removeNth_removeNth {X : Type u} {n : ℕ} (x : Fin (n + 3) → X)
    {i j : Fin n} (h : i ≤ j) :
    j.castSucc.succ.removeNth (i.castSucc.castSucc.succ.removeNth x) =
      i.castSucc.succ.removeNth (j.succ.castSucc.succ.removeNth x) := by
  rw [Fin.removeNth_removeNth_eq_swap, Fin.succ_predAbove_succ, Fin.castSucc_predAbove_castSucc,
    Fin.predAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr h),
    Fin.castPred_castSucc, Fin.succ_succAbove_succ, Fin.castSucc_succAbove_castSucc,
    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr h)]

open scoped Classical in
private noncomputable def face {X : Type u} [MetricSpace X] {n : ℕ} {ℓ : ℝ} (x : ProperChain X (n + 1) ℓ)
    (i : Fin n) : ProperChain X n ℓ →₀ ℤ :=
  if h : IsStrictlyBetween (x.val i.castSucc.castSucc) (x.val i.castSucc.succ)
      (x.val i.succ.succ) then Finsupp.single (x.delete i h) 1 else 0

private noncomputable def faceMap {X : Type u} [MetricSpace X] {n : ℕ} {ℓ : ℝ} (i : Fin n) :
    (ProperChain X (n + 1) ℓ →₀ ℤ) →ₗ[ℤ] (ProperChain X n ℓ →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => face x i)

private theorem faceMap_single {X : Type u} [MetricSpace X] {n : ℕ} {ℓ : ℝ} (x : ProperChain X (n + 1) ℓ)
    (i : Fin n) : faceMap i (Finsupp.single x 1) = face x i := by
  simp [faceMap]

-- A pair of deletions contributes exactly when the final tuple retains the original length.
private theorem faceMap_face_comm {X : Type u} [MetricSpace X] {n : ℕ} {ℓ : ℝ} (x : ProperChain X (n + 2) ℓ)
    {i j : Fin n} (hij : i ≤ j) :
    faceMap j (face x i.castSucc) = faceMap i (face x j.succ) := by
  classical
  have hword := removeNth_removeNth x.val hij
  by_cases hlen : chainLength (j.castSucc.succ.removeNth
      (i.castSucc.castSucc.succ.removeNth x.val)) = ℓ
  · have hs (k : Fin (n + 1)) (m : Fin n)
        (h : chainLength (m.castSucc.succ.removeNth (k.castSucc.succ.removeNth x.val)) = ℓ) :
        IsStrictlyBetween (x.val k.castSucc.castSucc) (x.val k.castSucc.succ)
          (x.val k.succ.succ) := by
      apply (chainLength_removeNth_eq_iff x k).1
      apply le_antisymm ((chainLength_removeNth_le x.val k).trans_eq x.property.2)
      exact h.symm.le.trans (chainLength_removeNth_le (k.castSucc.succ.removeNth x.val) m)
    have hi := hs i.castSucc j hlen
    have hj := hs j.succ i (hword ▸ hlen)
    have hi' := (chainLength_removeNth_eq_iff (x.delete i.castSucc hi) j).1
      (by simpa only [ProperChain.delete_val] using hlen)
    have hj' := (chainLength_removeNth_eq_iff (x.delete j.succ hj) i).1
      (by simpa only [ProperChain.delete_val, ← hword] using hlen)
    simp only [face, dite_eq_left hi, dite_eq_left hj, faceMap_single, dite_eq_left hi', dite_eq_left hj']
    exact congrArg (fun z => Finsupp.single z (1 : ℤ)) (Subtype.ext hword)
  · have hz (k : Fin (n + 1)) (m : Fin n)
        (h : chainLength (m.castSucc.succ.removeNth (k.castSucc.succ.removeNth x.val)) ≠ ℓ) :
        faceMap m (face x k) = 0 := by
      unfold face
      split
      · rename_i hk
        rw [faceMap_single]
        have hm := not_imp_not.mpr (chainLength_removeNth_eq_iff (x.delete k hk) m).2
          (by simpa only [ProperChain.delete_val] using h)
        simp only [face, dite_eq_right hm]
      · exact map_zero _
    rw [hz i.castSucc j hlen, hz j.succ i (hword ▸ hlen)]

/-- The magnitude differential from degree `n + 1` to degree `n`, extended linearly from
the signed deletions of smooth interior vertices. -/
noncomputable def magnitudeBoundary (X : Type u) [MetricSpace X] (ℓ : ℝ) (n : ℕ) :
    (ProperChain X (n + 1) ℓ →₀ ℤ) →ₗ[ℤ] (ProperChain X n ℓ →₀ ℤ) :=
  ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • faceMap i

private theorem magnitudeBoundary_comp {X : Type u} [MetricSpace X] (ℓ : ℝ) (n : ℕ) :
    (magnitudeBoundary X ℓ n).comp (magnitudeBoundary X ℓ (n + 1)) = 0 := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply, magnitudeBoundary,
    LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, faceMap_single, Finset.smul_sum]
  -- Group the two orders of deleting the same pair of interior vertices.
  rw [Fin.sum_sum_eq_sum_triangle_add]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  have hij : i ≤ j := Finset.mem_Ici.mp hj
  simp only [Fin.val_castSucc, Fin.val_succ, ← mul_smul, ← pow_add, faceMap_face_comm x hij]
  have he : i.val + 1 + (j.val + 1) + 1 = j.val + 1 + 1 + (i.val + 1) := by omega
  rw [← he, pow_succ]
  simp

/-- The integral magnitude chain complex of a metric space at length `ℓ`. -/
@[expose] noncomputable def magnitudeComplex (X : Type u) [MetricSpace X] (ℓ : ℝ) :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℤ (ProperChain X n ℓ →₀ ℤ))
    (fun n => ModuleCat.ofHom (magnitudeBoundary X ℓ n))
    (by
      intro n
      apply ModuleCat.hom_ext
      exact magnitudeBoundary_comp ℓ n)

/-- The complex uses the magnitude boundary in adjacent degrees. -/
theorem magnitudeComplex_d (X : Type u) [MetricSpace X] (ℓ : ℝ) (n : ℕ) :
    (magnitudeComplex X ℓ).d (n + 1) n = ModuleCat.ofHom (magnitudeBoundary X ℓ n) := by
  unfold magnitudeComplex
  exact ChainComplex.of_d (fun k => ModuleCat.of ℤ (ProperChain X k ℓ →₀ ℤ))
    (fun k => ModuleCat.ofHom (magnitudeBoundary X ℓ k)) n

open scoped Classical in
/-- On a basis chain, the differential deletes each smooth interior vertex in turn,
with sign `(-1)^(i + 1)` for the interior index `i : Fin n`. -/
theorem magnitudeComplex_d_single {X : Type u} [MetricSpace X] {n : ℕ} {ℓ : ℝ} (x : ProperChain X (n + 1) ℓ) :
    (magnitudeComplex X ℓ).d (n + 1) n (Finsupp.single x 1) =
      ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) •
        (if h : IsStrictlyBetween (x.val i.castSucc.castSucc) (x.val i.castSucc.succ)
            (x.val i.succ.succ) then Finsupp.single (x.delete i h) 1 else 0) := by
  rw [magnitudeComplex_d]
  change magnitudeBoundary X ℓ n (Finsupp.single x 1) = _
  simp only [magnitudeBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
    faceMap_single, face]

/-- The integral magnitude homology module in degree `n` at length `ℓ`. -/
noncomputable abbrev magnitudeHomology (X : Type u) [MetricSpace X] (n : ℕ) (ℓ : ℝ) :
    ModuleCat.{u} ℤ :=
  (magnitudeComplex X ℓ).homology n

end Metric
