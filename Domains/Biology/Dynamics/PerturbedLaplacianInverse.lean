/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The inverse of a non-singular perturbed Laplacian

A perturbed directed Laplacian is `P = L - diagonal δ`, where `L` has nonnegative off-diagonal
entries and zero column sums and `δ ≥ 0`.

## Main results

`WantedExt.Biology.PerturbedLaplacianInverseWanted.inverse_nonpos`: a non-singular perturbed
Laplacian has an entrywise nonpositive inverse. If the positive-weight digraph of `L` is
strongly connected, every entry `(P⁻¹) i j` is strictly negative and equals minus the spanning
in-tree weight at `i` of a completion of `P` outside row `j` and column `i`, divided by the
spanning in-tree weight at the added vertex of an extension of `P` by one vertex.

## Proof outline

For the sign, a positive entry of a row `y` of `P⁻¹` would give, by a maximum principle on
`y P = eᵢ`, a set of vertices whose principal block of `P` has zero column sums and no outgoing
entries, so `P` would be singular. For the formula, the extension of `P` whose added vertex
feeds only vertex `j` has invariant in-tree weights (the Markov chain tree theorem), and its
equation on the original vertices reads `P w = -w₀ eⱼ`. Contracting the added vertex into `j`
turns its spanning in-trees into those of a completion of `P` outside row `j`. Both tree
weights depend only on entries that `P` determines, so every admissible choice gives the same
quotient. The source argues instead through the adjugate and the matrix-tree theorem for
minors.

Source: I. Mirzaev and D. M. Bortz, *Laplacian Dynamics with Synthesis and Degradation*,
Bull. Math. Biol. 77(6) (2015) 1013–1045, https://doi.org/10.1007/s11538-015-0075-7, §4.1
and §4.2; preprint arXiv:1404.6477, https://doi.org/10.48550/arXiv.1404.6477.
-/

@[expose] public section

namespace WantedExt.Biology.PerturbedLaplacianInverseWanted

open Finset Matrix ProbabilityTheory MathlibExt.Biology.Dynamics.SystemsBiology

/-- A strongly connected column-convention Laplacian agreeing with `P` outside row `j`
and column `i`. -/
def IsCofactorCompletion {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (i j : ι)
    (H : Matrix ι ι ℝ) : Prop :=
  IsRateMatrix Hᵀ ∧ IsIrreducible Hᵀ ∧
    ∀ a b, a ≠ j → b ≠ i → H a b = P a b

/-- A strongly connected column-convention Laplacian on the original vertices and one
additional vertex `none`, with original block `P`. Outgoing edges from `none` are
permitted, subject to strong connectivity. -/
def IsPerturbationExtension {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ)
    (K : Matrix (Option ι) (Option ι) ℝ) : Prop :=
  IsRateMatrix Kᵀ ∧ IsIrreducible Kᵀ ∧
    ∀ a b, K (some a) (some b) = P a b

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The in-tree weight at `r` only depends on the rows of `Q` other than row `r`. -/
private theorem treeWeight_congr {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q Q' : Matrix κ κ ℝ} {r : κ} (h : ∀ x, x ≠ r → ∀ y, Q x y = Q' x y) :
    treeWeight Q r = treeWeight Q' r := by
  unfold treeWeight
  exact Finset.sum_congr rfl fun t _ =>
    Finset.prod_congr rfl fun x hx => h x (Finset.ne_of_mem_erase hx) _

private theorem prod_erase_eq_prod_ite {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : κ → ℝ) (r : κ) : ∏ x ∈ univ.erase r, F x = ∏ x, if x = r then 1 else F x := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ r), ite_eq_left rfl, one_mul]
  exact Finset.prod_congr rfl fun x hx => (ite_eq_right (Finset.ne_of_mem_erase hx)).symm

omit [Fintype ι] [DecidableEq ι] in
/-- A non-root vertex of an in-tree is not fixed. -/
private theorem isInTree_apply_ne {κ : Type*} {r : κ} {t : κ → κ} (ht : IsInTree r t)
    {x : κ} (hx : x ≠ r) : t x ≠ x := by
  intro htx
  obtain ⟨k, hk⟩ := ht.2 x
  rw [Function.iterate_fixed htx] at hk
  exact hx hk

/-- The admissible targets of `a` when the edge `a → j` of `t'` may be split through the
added vertex `none`. -/
private def splitTargets (i j : ι) (t' : ι → ι) (a : ι) : Finset (Option ι) :=
  if a = i then {some i} else if t' a = j then {some j, none} else {some (t' a)}

omit [Fintype ι] in
/-- Splitting the edges into `j` of an in-tree through `none`, with `none → j`, gives an
in-tree. -/
private theorem isInTree_split {i j : ι} {t' : ι → ι} (ht' : IsInTree i t')
    {x : ι → Option ι} (hx : ∀ a, x a ∈ splitTargets i j t' a) :
    IsInTree (some i) (fun o => o.elim (some j) x) := by
  set T : Option ι → Option ι := fun o => o.elim (some j) x with hT
  have hxi : x i = some i := by simpa [splitTargets] using hx i
  have hsome : ∀ n a, t'^[n] a = i → ∃ k, T^[k] (some a) = some i := by
    intro n
    induction n with
    | zero => intro a ha; exact ⟨0, by simp [← ha]⟩
    | succ n ih =>
      intro a ha
      rw [Function.iterate_succ_apply] at ha
      obtain ⟨k, hk⟩ := ih _ ha
      by_cases hai : a = i
      · exact ⟨0, by simp [hai]⟩
      have hxa := hx a
      simp only [splitTargets, hai, ↓reduceIte] at hxa
      split_ifs at hxa with hj
      · rcases Finset.mem_insert.1 hxa with h | h
        · refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply]
          simpa [T, h, hj] using hk
        · refine ⟨k + 2, ?_⟩
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          simpa [T, Finset.mem_singleton.1 h, hj] using hk
      · refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        simpa [T, Finset.mem_singleton.1 hxa] using hk
  refine ⟨by simp [T, hxi], fun o => ?_⟩
  cases o with
  | none =>
    obtain ⟨n, hn⟩ := ht'.2 j
    obtain ⟨k, hk⟩ := hsome n j hn
    exact ⟨k + 1, by rw [Function.iterate_succ_apply]; simpa [T] using hk⟩
  | some a =>
    obtain ⟨n, hn⟩ := ht'.2 a
    exact hsome n a hn

omit [Fintype ι] [DecidableEq ι] in
/-- Contracting `none` into `j`, for an in-tree with `none → j`, gives an in-tree. -/
private theorem isInTree_contract {i j : ι} {t : Option ι → Option ι}
    (ht : IsInTree (some i) t) (hnone : t none = some j) :
    IsInTree i (fun a => (t (some a)).getD j) := by
  set c : ι → ι := fun a => (t (some a)).getD j with hc
  have key : ∀ n o, t^[n] o = some i → ∃ k, c^[k] (o.getD j) = i := by
    intro n
    induction n with
    | zero =>
      intro o ho
      rw [Function.iterate_zero_apply] at ho
      exact ⟨0, by simp [ho]⟩
    | succ n ih =>
      intro o ho
      rw [Function.iterate_succ_apply] at ho
      obtain ⟨k, hk⟩ := ih _ ho
      cases o with
      | none => exact ⟨k, by simpa [hnone] using hk⟩
      | some a => exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  refine ⟨by simp [c, ht.1], fun a => ?_⟩
  obtain ⟨n, hn⟩ := ht.2 (some a)
  simpa using key n (some a) hn

/-- **Contracting a vertex with a single outgoing edge.** If the only jump out of `none` goes
to `j`, with rate `1`, the in-tree weights at the original vertices are those of the matrix
in which the jumps into `none` are redirected to `j`. -/
private theorem treeWeight_contract {Q : Matrix (Option ι) (Option ι) ℝ} (j : ι)
    (hQ : ∀ b, Q none (some b) = if b = j then 1 else 0) (i : ι) :
    treeWeight Q (some i) =
      treeWeight (Matrix.of fun a b => Q (some a) (some b) + if b = j then Q (some a) none
        else 0) i := by
  classical
  set f : ι → Option ι → ℝ := fun a y => if a = i then 1 else Q (some a) y with hf
  -- the left side as a sum over in-trees with `none → j`
  have hL : treeWeight Q (some i) =
      ∑ t ∈ univ.filter (fun t : Option ι → Option ι => IsInTree (some i) t ∧
        t none = some j), ∏ a, f a (t (some a)) := by
    unfold treeWeight
    rw [← Finset.filter_filter,
      Finset.sum_filter (fun t : Option ι → Option ι => t none = some j)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htree := (Finset.mem_filter.1 ht).2
    rw [prod_erase_eq_prod_ite, Fintype.prod_option, ite_eq_right (by simp)]
    have hrest : ∏ a, (if some a = some i then 1 else Q (some a) (t (some a))) =
        ∏ a, f a (t (some a)) := Finset.prod_congr rfl fun a _ => by simp [f]
    rw [hrest]
    obtain ⟨b, hb⟩ : ∃ b, t none = some b :=
      Option.ne_none_iff_exists'.1 (isInTree_apply_ne htree (by simp))
    rw [hb, hQ]
    by_cases hbj : b = j
    · simp [hbj]
    · simp [hbj]
  -- the right side as a sum over in-trees and split edges
  have hR : treeWeight (Matrix.of fun a b => Q (some a) (some b) +
      if b = j then Q (some a) none else 0) i =
      ∑ p ∈ (univ.filter (IsInTree i)).sigma
        (fun t' : ι → ι => Fintype.piFinset (splitTargets i j t')), ∏ a, f a (p.2 a) := by
    unfold treeWeight
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [← Finset.prod_univ_sum, prod_erase_eq_prod_ite]
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases hai : a = i
    · simp [hai, splitTargets, f]
    · by_cases hj : t' a = j
      · rw [show splitTargets i j t' a = {some j, none} by simp [splitTargets, hai, hj],
          Finset.sum_pair (by simp)]
        simp [hai, hj, f]
      · simp [hai, hj, splitTargets, f]
  rw [hL, hR]
  refine Finset.sum_nbij' (fun t => ⟨fun a => (t (some a)).getD j, fun a => t (some a)⟩)
    (fun p o => o.elim (some j) p.2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨htree, hnone⟩ := (Finset.mem_filter.1 ht).2
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_univ, true_and,
      Fintype.mem_piFinset]
    refine ⟨isInTree_contract htree hnone, fun a => ?_⟩
    unfold splitTargets
    by_cases hai : a = i
    · simp [hai, htree.1]
    · rw [ite_eq_right hai]
      rcases h : t (some a) with _ | b
      · simp [h]
      · by_cases hbj : b = j
        · simp [h, hbj]
        · simp [h, hbj]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_univ, true_and,
      Fintype.mem_piFinset] at hp
    simp only [Finset.mem_filter, mem_univ, true_and]
    exact ⟨isInTree_split hp.1 hp.2, rfl⟩
  · intro t ht
    have hnone := (Finset.mem_filter.1 ht).2.2
    funext o
    cases o with
    | none => exact hnone.symm
    | some a => rfl
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_univ, true_and,
      Fintype.mem_piFinset] at hp
    obtain ⟨t', x⟩ := p
    obtain ⟨ht', hx⟩ := hp
    have h1 : (fun a => (x a).getD j) = t' := by
      funext a
      have hxa := hx a
      by_cases hai : a = i
      · subst hai
        have hxa' : x a = some a := by simpa [splitTargets] using hxa
        simpa [hxa'] using (show t' a = a from ht'.1).symm
      · by_cases hj : t' a = j
        · simp only [splitTargets, hai, hj, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hxa
          rcases hxa with h | h
          · simp [h, hj]
          · simp [h, hj]
        · simp only [splitTargets, hai, hj, ↓reduceIte, Finset.mem_singleton] at hxa
          simp [hxa]
    exact Sigma.ext h1 HEq.rfl

/-- The extension of `P` by one vertex `none`, which receives `δ` and sends `k`. -/
private noncomputable def borderedLaplacian (P : Matrix ι ι ℝ) (δ k : ι → ℝ) :
    Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun x y =>
    match x, y with
    | some a, some b => P a b
    | none, some b => δ b
    | some a, none => k a
    | none, none => -∑ a, k a

omit [DecidableEq ι] in
@[simp] private theorem borderedLaplacian_some_some (P : Matrix ι ι ℝ) (δ k : ι → ℝ) (a b : ι) :
    borderedLaplacian P δ k (some a) (some b) = P a b := rfl

omit [DecidableEq ι] in
@[simp] private theorem borderedLaplacian_none_some (P : Matrix ι ι ℝ) (δ k : ι → ℝ) (b : ι) :
    borderedLaplacian P δ k none (some b) = δ b := rfl

omit [DecidableEq ι] in
@[simp] private theorem borderedLaplacian_some_none (P : Matrix ι ι ℝ) (δ k : ι → ℝ) (a : ι) :
    borderedLaplacian P δ k (some a) none = k a := rfl

omit [DecidableEq ι] in
@[simp] private theorem borderedLaplacian_none_none (P : Matrix ι ι ℝ) (δ k : ι → ℝ) :
    borderedLaplacian P δ k none none = -∑ a, k a := rfl

variable {L P : Matrix ι ι ℝ} {δ : ι → ℝ}

private theorem sum_col (hL : IsRateMatrix Lᵀ) (hP : P = L - diagonal δ) (a : ι) :
    ∑ b, P b a = -δ a := by
  have h := hL.sum_row a
  simp only [transpose_apply] at h
  simp [hP, Finset.sum_sub_distrib, h, diagonal_apply]

omit [Fintype ι] in
private theorem offDiag (hP : P = L - diagonal δ) {a b : ι} (h : b ≠ a) : P b a = L b a := by
  simp [hP, diagonal_apply_ne _ h]

/-- **Sign of the inverse.** Each entry of the inverse of a non-singular perturbed Laplacian
is nonpositive. -/
private theorem inv_apply_nonpos (hL : IsRateMatrix Lᵀ) (hδ : ∀ i, 0 ≤ δ i)
    (hP : P = L - diagonal δ) (hdet : IsUnit P.det) (i j : ι) : (P⁻¹) i j ≤ 0 := by
  classical
  set y : ι → ℝ := fun b => (P⁻¹) i b with hy
  have heq : ∀ a, ∑ b, y b * P b a = (1 : Matrix ι ι ℝ) i a := by
    intro a
    rw [← nonsing_inv_mul P hdet, Matrix.mul_apply]
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image univ y ⟨j, mem_univ j⟩
  have hM : 0 < y m := lt_of_lt_of_le hpos (hm j (mem_univ j))
  set s := univ.filter (fun a => y a = y m) with hs
  -- the maximum principle on a maximal vertex
  have hmax : ∀ a ∈ s, δ a = 0 ∧ ∀ b ∉ s, P b a = 0 := by
    intro a ha
    have hya : y a = y m := (Finset.mem_filter.1 ha).2
    have hterm : ∀ b ∈ univ, (y b - y m) * P b a ≤ 0 := by
      intro b _
      by_cases hba : b = a
      · simp [hba, hya]
      · rw [offDiag hP hba]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hm b (mem_univ b)])
          (by simpa using hL.nonneg_of_ne (Ne.symm hba))
    have hsplit : ∑ b, y b * P b a = ∑ b, (y b - y m) * P b a - y m * δ a := by
      have : ∑ b, y b * P b a = ∑ b, (y b - y m) * P b a + y m * ∑ b, P b a := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [this, sum_col hL hP]
      ring
    have hone : 0 ≤ (1 : Matrix ι ι ℝ) i a := by
      rw [Matrix.one_apply]; split_ifs <;> norm_num
    have hsum := Finset.sum_nonpos hterm
    have hδa := mul_nonneg hM.le (hδ a)
    rw [heq] at hsplit
    have hz : ∑ b, (y b - y m) * P b a = 0 := by linarith
    refine ⟨?_, fun b hb => ?_⟩
    · have : y m * δ a = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hM.ne'
    · have h0 := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 hz b (mem_univ b)
      have hne : y b - y m ≠ 0 := by
        intro h
        exact hb (Finset.mem_filter.2 ⟨mem_univ b, by linarith⟩)
      exact (mul_eq_zero.1 h0).resolve_left hne
  have hcol : ∀ a ∈ s, ∑ b ∈ s, P b a = 0 := by
    intro a ha
    have h := Finset.sum_filter_add_sum_filter_not univ (fun b => b ∈ s) (fun b => P b a)
    rw [sum_col hL hP, (hmax a ha).1, neg_zero,
      Finset.sum_eq_zero (fun b hb => (hmax a ha).2 b (Finset.mem_filter.1 hb).2),
      add_zero] at h
    rw [← h]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  -- the principal block on `s` is singular
  set A : Matrix s s ℝ := P.submatrix (↑) (↑) with hA
  have hms : m ∈ s := Finset.mem_filter.2 ⟨mem_univ m, rfl⟩
  have hdetA : A.det = 0 := by
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun _ => 1, fun h => ?_, ?_⟩
    · simpa using congrFun h ⟨m, hms⟩
    · funext a
      simp only [vecMul, dotProduct, one_mul, Pi.zero_apply, A, submatrix_apply]
      rw [Finset.sum_coe_sort s (fun b => P b a)]
      exact hcol a a.2
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetA
  set u : ι → ℝ := fun a => if h : a ∈ s then v ⟨a, h⟩ else 0 with hu
  have hPu : P *ᵥ u = 0 := by
    funext b
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [← Finset.sum_subset (subset_univ s) (fun a _ ha => by simp [u, ha]),
      ← Finset.sum_coe_sort s (fun a => P b a * u a)]
    have hv' : ∀ a : s, P b a * u a = P b a * v a := fun a => by simp [u, a.2]
    rw [Finset.sum_congr rfl fun a _ => hv' a]
    by_cases hb : b ∈ s
    · have := congrFun hv ⟨b, hb⟩
      simpa [mulVec, dotProduct, A] using this
    · exact Finset.sum_eq_zero fun a _ => by rw [(hmax a a.2).2 b hb, zero_mul]
  have hu0 : u = 0 := by
    have : (P⁻¹ * P) *ᵥ u = u := by rw [nonsing_inv_mul P hdet, one_mulVec]
    rw [← this, ← mulVec_mulVec, hPu, mulVec_zero]
  exact hv0 (funext fun a => by simpa [u, a.2] using congrFun hu0 a)

/-- Some perturbation is positive when `P` is non-singular on a nonempty vertex set. -/
private theorem exists_delta_pos (hL : IsRateMatrix Lᵀ) (hδ : ∀ i, 0 ≤ δ i)
    (hP : P = L - diagonal δ) (hdet : IsUnit P.det) (a : ι) : ∃ b, 0 < δ b := by
  by_contra h
  simp only [not_exists, not_lt] at h
  refine hdet.ne_zero (Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun _ => 1, fun h1 => ?_, ?_⟩)
  · simpa using congrFun h1 a
  · funext c
    simp only [vecMul, dotProduct, one_mul, Pi.zero_apply]
    rw [sum_col hL hP, le_antisymm (h c) (hδ c), neg_zero]

private theorem isRateMatrix_borderedLaplacian (hL : IsRateMatrix Lᵀ) (hδ : ∀ i, 0 ≤ δ i)
    (hP : P = L - diagonal δ) {k : ι → ℝ} (hk : ∀ a, 0 ≤ k a) :
    IsRateMatrix (borderedLaplacian P δ k)ᵀ := by
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · cases x with
    | none =>
      cases y with
      | none => exact absurd rfl hxy
      | some b => simpa using hk b
    | some a =>
      cases y with
      | none => simpa using hδ a
      | some b =>
        have hba : b ≠ a := fun h => hxy (by rw [h])
        simp only [transpose_apply, borderedLaplacian_some_some, offDiag hP hba]
        simpa using hL.nonneg_of_ne (Ne.symm hba)
  · simp only [transpose_apply]
    rw [Fintype.sum_option]
    cases x with
    | none => simp
    | some a => simp [sum_col hL hP]

private theorem isIrreducible_borderedLaplacian (hirr : IsIrreducible Lᵀ) (hP : P = L - diagonal δ)
    {k : ι → ℝ} (hδpos : ∀ _ : ι, ∃ b, 0 < δ b) (hkpos : ∀ _ : ι, ∃ c, 0 < k c) :
    IsIrreducible (borderedLaplacian P δ k)ᵀ := by
  have hsome : ∀ a b, Relation.ReflTransGen
      (fun x y => x ≠ y ∧ 0 < (borderedLaplacian P δ k)ᵀ x y) (some a) (some b) := by
    intro a b
    refine Relation.ReflTransGen.lift
      (p := fun x y => x ≠ y ∧ 0 < (borderedLaplacian P δ k)ᵀ x y) some (fun c d hcd => ?_) a b
      (hirr a b)
    have hdc : d ≠ c := Ne.symm hcd.1
    exact ⟨by simpa using hcd.1, by simpa [offDiag hP hdc] using hcd.2⟩
  intro x y
  cases x with
  | none =>
    cases y with
    | none => exact Relation.ReflTransGen.refl
    | some b =>
      obtain ⟨c, hc⟩ := hkpos b
      exact Relation.ReflTransGen.head ⟨by simp, by simpa using hc⟩ (hsome c b)
  | some a =>
    cases y with
    | none =>
      obtain ⟨b, hb⟩ := hδpos a
      exact Relation.ReflTransGen.tail (hsome a b) ⟨by simp, by simpa using hb⟩
    | some b => exact hsome a b

end Helpers

/-- Every nonsingular perturbed directed Laplacian `P = L - diagonal δ`, with nonnegative
perturbations, has an entrywise nonpositive inverse. Here `IsRateMatrix Lᵀ` expresses
nonnegative off-diagonal entries and zero column sums; strong connectivity is not required
for this conclusion.

If the positive-weight digraph of `L` is strongly connected, the inverse is strictly negative.
Strongly connected auxiliary Laplacians exist, and for every admissible choice the entry
`(P⁻¹) i j` is minus the spanning in-tree weight at `i` in a completion outside row `j` and
column `i`, divided by the spanning in-tree weight at the added vertex in an extension of `P`.
The transposes in `treeWeight` convert the column convention to its row convention.

Source: I. Mirzaev and D. M. Bortz, *Laplacian Dynamics with Synthesis and Degradation*,
Bull. Math. Biol. 77(6) (2015) 1013–1045, https://doi.org/10.1007/s11538-015-0075-7, §4.1,
Eqs. (32)–(34) and the display after (34) (strongly connected case), and §4.2, Eq. (35)
(general case); preprint arXiv:1404.6477, https://doi.org/10.48550/arXiv.1404.6477. The
numerator rebuilds row `j`, the row that the minor of `(P⁻¹) i j` deletes, where the display
after (34) rebuilds row `i`.
-/
public theorem inverse_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L P : Matrix ι ι ℝ) (δ : ι → ℝ) (hL : IsRateMatrix Lᵀ)
    (hδ : ∀ i, 0 ≤ δ i) (hP : P = L - diagonal δ) (hnonsingular : IsUnit P) :
    (∀ i j, (P⁻¹) i j ≤ 0) ∧
      (IsIrreducible Lᵀ →
        (∃ K : Matrix (Option ι) (Option ι) ℝ, IsPerturbationExtension P K) ∧
        ∀ i j,
          (∃ H : Matrix ι ι ℝ, IsCofactorCompletion P i j H) ∧
          (P⁻¹) i j < 0 ∧
          ∀ (H : Matrix ι ι ℝ) (K : Matrix (Option ι) (Option ι) ℝ),
            IsCofactorCompletion P i j H → IsPerturbationExtension P K →
              (P⁻¹) i j = -(treeWeight Hᵀ i) / treeWeight Kᵀ none) := by
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).1 hnonsingular
  have hδpos := exists_delta_pos hL hδ hP hdet
  refine ⟨inv_apply_nonpos hL hδ hP hdet, fun hirr => ⟨?_, fun i j => ?_⟩⟩
  · exact ⟨borderedLaplacian P δ fun _ => 1,
      isRateMatrix_borderedLaplacian hL hδ hP (fun _ => zero_le_one),
      isIrreducible_borderedLaplacian hirr hP hδpos (fun b => ⟨b, one_pos⟩), fun _ _ => rfl⟩
  -- the completion that adds `δ` to row `j`
  set H₀ : Matrix ι ι ℝ := Matrix.of fun b a => P b a + if b = j then δ a else 0
  have hH₀col : ∀ a, ∑ b, H₀ b a = 0 := by
    intro a
    simp [H₀, Finset.sum_add_distrib, sum_col hL hP]
  have hH₀ : IsCofactorCompletion P i j H₀ := by
    have hle : ∀ a b, b ≠ a → L b a ≤ H₀ b a := by
      intro a b hba
      simp only [H₀, of_apply, offDiag hP hba]
      split_ifs <;> linarith [hδ a]
    refine ⟨⟨fun a b hab => ?_, fun a => by simpa using hH₀col a⟩, fun a b => ?_,
      fun a b ha _ => by simp [H₀, ha]⟩
    · simpa using le_trans (by simpa using hL.nonneg_of_ne hab) (hle a b (Ne.symm hab))
    · refine Relation.ReflTransGen.mono (p := fun x y => x ≠ y ∧ 0 < H₀ᵀ x y)
        (fun c d hcd => ⟨hcd.1, ?_⟩) a b (hirr a b)
      simpa using lt_of_lt_of_le (by simpa using hcd.2) (hle c d (Ne.symm hcd.1))
  -- the extension whose added vertex feeds only `j`
  set k : ι → ℝ := fun a => if a = j then 1 else 0
  set K₀ := borderedLaplacian P δ k
  have hK₀ : IsPerturbationExtension P K₀ :=
    ⟨isRateMatrix_borderedLaplacian hL hδ hP (fun a => by simp only [k]; split_ifs <;> norm_num),
      isIrreducible_borderedLaplacian hirr hP hδpos (fun _ => ⟨j, by simp [k]⟩), fun _ _ => rfl⟩
  set w := treeWeight K₀ᵀ with hw
  have hwpos : ∀ x, 0 < w x := treeWeight_pos hK₀.1 hK₀.2.1
  -- the Markov chain tree theorem on the extension
  have hinv : (P⁻¹) i j = -w (some i) / w none := by
    have hkw : K₀ *ᵥ w = 0 := by
      rw [← vecMul_transpose]
      exact treeWeight_vecMul_eq_zero hK₀.1.sum_row
    have hPv : P *ᵥ (fun b => w (some b)) = fun a => -(w none * k a) := by
      funext a
      have h := congrFun hkw (some a)
      simp only [mulVec, dotProduct, Pi.zero_apply] at h
      rw [Fintype.sum_option] at h
      simp only [K₀, borderedLaplacian_some_none, borderedLaplacian_some_some] at h
      simp only [mulVec, dotProduct]
      linarith
    have hv : (fun b => w (some b)) = P⁻¹ *ᵥ (P *ᵥ fun b => w (some b)) := by
      rw [mulVec_mulVec, nonsing_inv_mul P hdet, one_mulVec]
    have hi := congrFun hv i
    rw [hPv] at hi
    simp [mulVec, dotProduct, k, Finset.sum_neg_distrib] at hi
    rw [eq_div_iff (hwpos none).ne']
    linarith
  -- contracting the added vertex gives the completion `H₀`
  have hcontract : w (some i) = treeWeight H₀ᵀ i := by
    rw [hw, treeWeight_contract (Q := K₀ᵀ) j (fun b => by simp [K₀, k]) i]
    congr 1
  have hnum : ∀ H, IsCofactorCompletion P i j H → treeWeight Hᵀ i = treeWeight H₀ᵀ i := by
    intro H hH
    refine treeWeight_congr fun a hai b => ?_
    simp only [transpose_apply]
    by_cases hbj : b = j
    · subst hbj
      have h1 := hH.1.sum_row a
      have h2 := hH₀.1.sum_row a
      simp only [transpose_apply] at h1 h2
      rw [← Finset.add_sum_erase _ _ (mem_univ b)] at h1 h2
      have hrest : ∑ c ∈ univ.erase b, H c a = ∑ c ∈ univ.erase b, H₀ c a :=
        Finset.sum_congr rfl fun c hc => by
          rw [hH.2.2 c a (Finset.ne_of_mem_erase hc) hai,
            hH₀.2.2 c a (Finset.ne_of_mem_erase hc) hai]
      linarith
    · rw [hH.2.2 b a hbj hai, hH₀.2.2 b a hbj hai]
  have hden : ∀ K, IsPerturbationExtension P K → treeWeight Kᵀ none = w none := by
    intro K hK
    refine treeWeight_congr fun x hx y => ?_
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    simp only [transpose_apply]
    cases y with
    | some b => rw [hK.2.2, hK₀.2.2]
    | none =>
      have h1 := hK.1.sum_row (some a)
      have h2 := hK₀.1.sum_row (some a)
      simp only [transpose_apply] at h1 h2
      rw [Fintype.sum_option] at h1 h2
      simp only [hK.2.2, hK₀.2.2] at h1 h2
      linarith
  refine ⟨⟨H₀, hH₀⟩, ?_, fun H K hH hK => ?_⟩
  · rw [hinv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hwpos _)) (hwpos _)
  · rw [hinv, hnum H hH, hden K hK, hcontract]

end WantedExt.Biology.PerturbedLaplacianInverseWanted
