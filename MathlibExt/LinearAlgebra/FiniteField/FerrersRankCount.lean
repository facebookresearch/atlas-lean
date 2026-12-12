/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Matrix ranks on a Ferrers board

Append a column in its allowed coordinate space. The old column span lies inside that space:
columns in the span preserve rank, and all others increase it by one. Iterating this dichotomy
sums the products of the two fiber sizes over subsets of pivot columns.
-/

namespace Matrix.FerrersCount

open Module

private abbrev Board (K : Type*) [Field K] (m : ℕ) {n : ℕ} (b : Fin n → ℕ) :=
  {A : Matrix (Fin m) (Fin n) K // ∀ i j, b j ≤ i.val → A i j = 0}

private abbrev Col (K : Type*) [Field K] (m h : ℕ) :=
  {v : Fin m → K // ∀ i : Fin m, h ≤ i.val → v i = 0}

section
variable {K : Type*} [Field K] {m n : ℕ} (b : Fin (n + 1) → ℕ)

private def snocBoard (A : Board K m (fun j : Fin n ↦ b j.castSucc))
    (v : Col K m (b (Fin.last n))) : Board K m b :=
  ⟨Matrix.of (fun i j ↦ Fin.snoc (α := fun _ ↦ Fin m → K) A.val.col v.val j i), by
    intro i j
    cases j using Fin.lastCases with
    | last => simpa only [Matrix.of_apply, Fin.snoc_last] using v.property i
    | cast j =>
      simpa only [Matrix.of_apply, Fin.snoc_castSucc, Matrix.col_apply] using A.property i j⟩

private def splitEquiv : Board K m b ≃
    Board K m (fun j : Fin n ↦ b j.castSucc) × Col K m (b (Fin.last n)) where
  toFun M := (⟨Matrix.of (fun i j ↦ M.val i j.castSucc), fun i j ↦ M.property i j.castSucc⟩,
    ⟨M.val.col (Fin.last n), fun i ↦ M.property i (Fin.last n)⟩)
  invFun p := snocBoard b p.1 p.2
  left_inv M := by
    apply Subtype.ext
    ext i j
    cases j using Fin.lastCases <;>
      simp only [snocBoard, Matrix.of_apply, Fin.snoc_last (α := fun _ ↦ Fin m → K),
        Fin.snoc_castSucc (α := fun _ ↦ Fin m → K), Matrix.col_apply]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      simp only [snocBoard, Matrix.of_apply, Fin.snoc_castSucc (α := fun _ ↦ Fin m → K),
        Matrix.col_apply]
    · apply Subtype.ext
      funext i
      simp only [snocBoard, Matrix.col_apply, Matrix.of_apply,
        Fin.snoc_last (α := fun _ ↦ Fin m → K)]

private theorem rank_snocBoard (A : Board K m (fun j : Fin n ↦ b j.castSucc))
    (v : Col K m (b (Fin.last n))) :
    (snocBoard b A v).val.rank = Module.finrank K
      ↥(Submodule.span K (Set.range A.val.col) ⊔ Submodule.span K {v.val}) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  change Module.finrank K (Submodule.span K (Set.range (Fin.snoc A.val.col v.val))) = _
  rw [Fin.range_snoc, Submodule.span_insert, sup_comm]

end

open scoped Classical in
private theorem split_count (K : Type*) [Field K] [Finite K] (m n : ℕ)
    (b : Fin (n + 1) → ℕ) (r : ℕ) :
    Nat.card {A : Board K m b // A.val.rank = r} =
      letI := Fintype.ofFinite (Board K m (fun j : Fin n ↦ b j.castSucc))
      ∑ A : Board K m (fun j : Fin n ↦ b j.castSucc),
        Nat.card {v : Col K m (b (Fin.last n)) // Module.finrank K
          ↥(Submodule.span K (Set.range A.val.col) ⊔ Submodule.span K {v.val}) = r} := by
  classical
  let P (A : Board K m (fun j : Fin n ↦ b j.castSucc)) (v : Col K m (b (Fin.last n))) :=
    Module.finrank K ↥(Submodule.span K (Set.range A.val.col) ⊔ Submodule.span K {v.val}) = r
  let _ := Fintype.ofFinite (Board K m (fun j : Fin n ↦ b j.castSucc))
  calc
    _ = Nat.card (Σ A, {v // P A v}) := by
      apply Nat.card_congr
      refine (Equiv.trans ?_ (Equiv.subtypeProdEquivSigmaSubtype P))
      symm
      apply (splitEquiv b).symm.subtypeEquiv
      intro p
      change P p.1 p.2 ↔ (snocBoard b p.1 p.2).val.rank = r
      rw [rank_snocBoard]
    _ = _ := Nat.card_sigma

private def supported (K : Type*) [Field K] (m h : ℕ) : Submodule K (Fin m → K) where
  carrier := {v | ∀ i : Fin m, h ≤ i.val → v i = 0}
  zero_mem' := by simp
  add_mem' hx hy i hi := by simp [Pi.add_apply, hx i hi, hy i hi]
  smul_mem' c x hx i hi := by simp [Pi.smul_apply, hx i hi]

private def colEquiv (K : Type*) [Field K] {m h : ℕ} (hm : h ≤ m) :
    Col K m h ≃ (Fin h → K) where
  toFun v i := v.val (i.castLE hm)
  invFun f := ⟨fun i ↦ if hi : i.val < h then f ⟨i.val, hi⟩ else 0,
    fun i hi ↦ by simp [not_lt.mpr hi]⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i.val < h
    · simp [hi, Fin.castLE]
    · simp [hi, v.property i (not_lt.mp hi)]
  right_inv f := by funext i; simp [Fin.castLE, i.isLt]

/-- Count height-`h` columns that bring the column span of `A` to dimension `r`. -/
private theorem column_fiber {K : Type*} [Field K] [Finite K] {m n h : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (hm : h ≤ m)
    (hA : ∀ i : Fin m, ∀ j : Fin n, h ≤ i.val → A i j = 0) (r : ℕ) :
    Nat.card {v : Col K m h // finrank K
      (Submodule.span K (Set.range A.col) ⊔ Submodule.span K {v.val} :
        Submodule K (Fin m → K)) = r} =
      (if A.rank = r then (Nat.card K) ^ r else 0) +
        (if A.rank + 1 = r then (Nat.card K) ^ h - (Nat.card K) ^ A.rank else 0) := by
  classical
  let S := Submodule.span K (Set.range A.col)
  let T := supported K m h
  have hST : S ≤ T := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact fun i hi ↦ hA i j hi)
  let P := S.comap T.subtype
  let e : P ≃ S :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, hST x.property⟩, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hS : finrank K S = A.rank := A.rank_eq_finrank_span_cols.symm
  have hP : Nat.card P = (Nat.card K) ^ A.rank := by
    rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K), hS]
  have hT : Nat.card T = (Nat.card K) ^ h := by
    change Nat.card (Col K m h) = _
    rw [Nat.card_congr (colEquiv K hm), Nat.card_fun, Nat.card_fin]
  have hout : Nat.card {v : Col K m h // v.val ∉ S} = (Nat.card K) ^ h - (Nat.card K) ^ A.rank :=
    (Set.ncard_compl (P : Set T) (Set.toFinite _)).trans (congrArg₂ Nat.sub hT hP)
  have hrank (v : Col K m h) : finrank K (S ⊔ Submodule.span K {v.val} : Submodule K (Fin m → K)) =
      if v.val ∈ S then A.rank else A.rank + 1 := by
    split_ifs with hv
    · rwa [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem ..).mpr hv)]
    · rw [Submodule.finrank_sup_span_singleton hv, hS]
  change Nat.card {v : Col K m h //
    finrank K (S ⊔ Submodule.span K {v.val} : Submodule K (Fin m → K)) = r} = _
  simp_rw [hrank, ite_eq_iff]
  by_cases h₀ : A.rank = r
  · subst r
    have hin : Nat.card {v : Col K m h // v.val ∈ S} = (Nat.card K) ^ A.rank := hP
    simpa using hin
  · by_cases h₁ : A.rank + 1 = r
    · simpa [h₀, h₁] using hout
    · simp [h₀, h₁]

private noncomputable abbrev count (K : Type*) [Field K] (m : ℕ) {n : ℕ}
    (b : Fin n → ℕ) (r : ℕ) := Nat.card {A : Board K m b // A.val.rank = r}

private theorem flat_count (K : Type*) [Field K] (m : ℕ) {n : ℕ} (b : Fin n → ℕ) (r : ℕ) :
    Nat.card {A : Matrix (Fin m) (Fin n) K // (∀ i j, b j ≤ i.val → A i j = 0) ∧ A.rank = r} =
      count K m b r := Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm

private theorem count_zero (K : Type*) [Field K] (m : ℕ) {n : ℕ} (b : Fin n → ℕ) :
    count K m b 0 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨⟨0, by simp⟩, by simp⟩, ?_⟩
  intro A
  apply Subtype.ext
  apply Subtype.ext
  have hr := A.prop
  change Module.finrank K A.val.val.toLin'.range = 0 at hr
  apply Matrix.toLin'.injective
  simpa only [map_zero, LinearMap.range_eq_bot] using Submodule.finrank_eq_zero.mp hr

private theorem count_empty (K : Type*) [Field K] (m : ℕ) (b : Fin 0 → ℕ) (r : ℕ) :
    count K m b (r + 1) = 0 := by
  have : IsEmpty {A : Board K m b // A.val.rank = r + 1} := ⟨fun A => by
    have ht := A.val.val.rank_le_width
    rw [A.prop] at ht
    omega⟩
  exact Nat.card_of_isEmpty

private theorem sum_rank (K : Type*) [Field K] (m : ℕ) {n : ℕ} (b : Fin n → ℕ)
    [Fintype (Board K m b)] (r c : ℕ) :
    (∑ A : Board K m b, if A.val.rank = r then c else 0) = c * count K m b r := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- Weight of a prescribed set of pivot columns for column heights `b`. -/
private def pivotWeight {n : ℕ} (q : ℕ) (b : Fin n → ℕ) (S : Finset (Fin n)) : ℕ :=
  ∏ j : Fin n, let d := (S.filter (· < j)).card
               if j ∈ S then q ^ b j - q ^ d else q ^ d

/-- Sum of the weights of all `r`-element pivot sets. -/
private def pivotSum {n : ℕ} (q : ℕ) (b : Fin n → ℕ) (r : ℕ) : ℕ :=
  ∑ S ∈ Finset.univ.powersetCard r, pivotWeight q b S

private theorem pivotSum_rank_zero {n : ℕ} (q : ℕ) (b : Fin n → ℕ) :
    pivotSum q b 0 = 1 := by
  simp [pivotSum, pivotWeight]

private theorem pivotSum_empty_succ (q : ℕ) (b : Fin 0 → ℕ) (r : ℕ) :
    pivotSum q b (r + 1) = 0 := by
  have h : (Finset.univ : Finset (Fin 0)).powersetCard (r + 1) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  rw [pivotSum, h, Finset.sum_empty]

private theorem weight_map {n : ℕ} (q : ℕ) (b : Fin (n + 1) → ℕ) (S : Finset (Fin n)) :
    pivotWeight q b (S.map Fin.castSuccEmb) =
      q ^ S.card * pivotWeight q (fun i => b i.castSucc) S := by
  unfold pivotWeight
  rw [Fin.prod_univ_castSucc]
  simp [Finset.filter_map, Function.comp_def, Finset.mem_map, mul_comm]

private theorem weight_insert_map {n : ℕ} (q : ℕ) (b : Fin (n + 1) → ℕ) (S : Finset (Fin n)) :
    pivotWeight q b (insert (Fin.last n) (S.map Fin.castSuccEmb)) =
      (q ^ b (Fin.last n) - q ^ S.card) * pivotWeight q (fun i => b i.castSucc) S := by
  unfold pivotWeight
  rw [Fin.prod_univ_castSucc]
  simp [Finset.filter_insert, not_lt_of_ge (Fin.le_last _), Finset.filter_map,
    Function.comp_def, Finset.mem_map, mul_comm]

private theorem sum_powersetCard_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α}
    (ha : a ∉ s) (r : ℕ) (f : Finset α → ℕ) :
    ∑ S ∈ (insert a s).powersetCard (r + 1), f S =
      (∑ S ∈ s.powersetCard (r + 1), f S) + ∑ S ∈ s.powersetCard r, f (insert a S) := by
  have hnot {k : ℕ} {S : Finset α} (h : S ∈ s.powersetCard k) : a ∉ S :=
    fun hS => ha ((Finset.mem_powersetCard.mp h).1 hS)
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image]
  · intro S hS T hT
    exact (Finset.insert_right_inj (hnot hS) (hnot hT)).mp
  · apply Finset.disjoint_left.mpr
    intro S hS ht
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp ht
    exact hnot hS (Finset.mem_insert_self _ _)

/-- Split the pivot sets according to whether the last column is a pivot. -/
private theorem pivotSum_succ {n : ℕ} (q : ℕ) (b : Fin (n + 1) → ℕ) (r : ℕ) :
    pivotSum q b (r + 1) =
      q ^ (r + 1) * pivotSum q (fun i => b i.castSucc) (r + 1) +
      (q ^ b (Fin.last n) - q ^ r) * pivotSum q (fun i => b i.castSucc) r := by
  unfold pivotSum
  rw [Fin.univ_castSuccEmb n, Finset.cons_eq_insert,
    sum_powersetCard_insert (by simp [Finset.mem_map])]
  simp only [Finset.powersetCard_map, Finset.sum_map, RelEmbedding.coe_toEmbedding,
    Finset.mapEmbedding_apply, weight_map, weight_insert_map, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro S hS <;> rw [(Finset.mem_powersetCard.mp hS).2]

private theorem count_step (K : Type*) [Field K] [Finite K] (m n : ℕ) (b : Fin (n + 1) → ℕ)
    (hb : ∀ j : Fin n, b j.castSucc ≤ b (Fin.last n)) (hm : b (Fin.last n) ≤ m) (r : ℕ) :
    count K m b (r + 1) = (Nat.card K) ^ (r + 1) * count K m (Fin.init b) (r + 1) +
      ((Nat.card K) ^ b (Fin.last n) - (Nat.card K) ^ r) * count K m (Fin.init b) r := by
  classical
  let old := Board K m (Fin.init b)
  let q := Nat.card K
  let h := b (Fin.last n)
  let _ := Fintype.ofFinite old
  have fiber (A : old) :
      Nat.card {v : Col K m h // Module.finrank K
        ↥(Submodule.span K (Set.range A.val.col) ⊔ Submodule.span K {v.val}) = r + 1} =
      (if A.val.rank = r + 1 then q ^ (r + 1) else 0) +
      (if A.val.rank = r then q ^ h - q ^ r else 0) := by
    have hA (i : Fin m) (j : Fin n) (hi : h ≤ i.val) := A.prop i j ((hb j).trans hi)
    rw [column_fiber A.val hm hA (r + 1)]
    simp only [Nat.add_left_inj]
    by_cases e : A.val.rank = r <;> simp [e, q, h]
  have split := split_count K m n b (r + 1)
  dsimp only at split
  change count K m b (r + 1) = ∑ A : old, Nat.card {v : Col K m h // Module.finrank K
    ↥(Submodule.span K (Set.range A.val.col) ⊔ Submodule.span K {v.val}) = r + 1} at split
  rw [split]
  simp_rw [fiber]
  rw [Finset.sum_add_distrib, sum_rank, sum_rank]

private theorem count_eq_pivotSum (K : Type*) [Field K] [Finite K] (m : ℕ) {n : ℕ}
    (b : Fin n → ℕ) (hb : Monotone b) (hm : ∀ j, b j ≤ m) (r : ℕ) :
    count K m b r = pivotSum (Nat.card K) b r := by
  induction n generalizing r with
  | zero => cases r with
    | zero => rw [count_zero, pivotSum_rank_zero]
    | succ r => rw [count_empty, pivotSum_empty_succ]
  | succ n ih =>
    have hpre : Monotone (Fin.init b) := fun _ _ h => hb h
    cases r with
    | zero => rw [count_zero, pivotSum_rank_zero]
    | succ r =>
      rw [count_step K m n b (fun j => hb (Fin.le_last _)) (hm _) r, pivotSum_succ,
        ih _ hpre (fun j => hm j.castSucc) (r + 1), ih _ hpre (fun j => hm j.castSucc) r]
      rfl

end Matrix.FerrersCount

namespace Matrix

open FerrersCount

/-- **Rank counts for matrices on a Ferrers board.** In an $m\times n$ rectangle over a field
of order $q$, allow nonzero entries only in the first $b_j$ rows of each column $j$, with
$0\le b_0\le\cdots\le b_{n-1}\le m$. Let $M_r$ count the supported matrices of rank $r$.
After appending a column of height $h$ at least as high as the previous columns, the new counts
satisfy $M'_0=M_0=1$ and

$$M'_{r+1}=q^{r+1}M_{r+1}+(q^h-q^r)M_r.$$

Equivalently, sum over all sets $S$ of $r$ pivot columns. With $s_j=|\{i\in S:i<j\}|$,
the factor for column $j$ is $q^{b_j}-q^{s_j}$ if $j\in S$, and $q^{s_j}$ otherwise.
The product counts matrices whose column rank increases exactly at $S$; infeasible profiles
contribute zero. Empty dimensions and zero heights are allowed.

Source: J. Haglund, *$q$-Rook Polynomials and Matrices over Finite Fields*, Advances in
Applied Mathematics 20 (1998), no. 4, 450–487, [DOI](https://doi.org/10.1006/aama.1998.0582),
read in [arXiv:math/9706219v1](https://arxiv.org/pdf/math/9706219v1), §1, (1), p. 1, and
§2, Definition 1 and Theorem 1, p. 6. Haglund counts square matrices on the board by rank via
$(q-1)^r q^{\operatorname{Area}(B)-r}R_r(B;q^{-1})$, using Garsia and Remmel's $q$-rook
polynomial. Haglund credits Solomon for the rectangular-board correspondence (§2, p. 5). The
column recurrence and pivot-column sum for arbitrary ambient rectangles are derived here. -/
public theorem natCard_ferrers_rank (K : Type*) [Field K] [Finite K] (m n : ℕ) (b : Fin n → ℕ)
    (hb : Monotone b) (hm : ∀ j, b j ≤ m) :
    let q := Nat.card K
    let M (w : ℕ) (c : Fin w → ℕ) (r : ℕ) := Nat.card {A : Matrix (Fin m) (Fin w) K //
      (∀ i j, c j ≤ i.val → A i j = 0) ∧ A.rank = r}
    M n b 0 = 1 ∧
      (∀ r, M n b r = ∑ S ∈ Finset.univ.powersetCard r, ∏ j : Fin n,
        let d := (S.filter (· < j)).card
        if j ∈ S then q ^ b j - q ^ d else q ^ d) ∧
      ∀ h, (∀ j, b j ≤ h) → h ≤ m → ∀ r,
        M (n + 1) (Fin.snoc b h) (r + 1) = q ^ (r + 1) * M n b (r + 1) +
          (q ^ h - q ^ r) * M n b r := by
  dsimp only
  simp_rw [flat_count]
  refine ⟨count_zero K m b, fun r => count_eq_pivotSum K m b hb hm r, ?_⟩
  intro h hbh hh r
  let c : Fin (n + 1) → ℕ := Fin.snoc b h
  have hle (j : Fin n) : c j.castSucc ≤ c (Fin.last n) := by
    simpa only [c, Fin.snoc_castSucc, Fin.snoc_last] using hbh j
  have hl : c (Fin.last n) ≤ m := by simpa only [c, Fin.snoc_last] using hh
  simpa only [c, Fin.snoc_last, Fin.init_snoc] using count_step K m n c hle hl r

end Matrix
