/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The largest dimension of a space of square-zero matrices

For a complex matrix space in which every member squares to zero, the leading positions of its
members form a directed graph with no path of length two. Restriction to these entries is
injective on the space. Thus the dimension is at most the size of a rectangular corner of the
matrix, and a balanced corner realizes the bound without any simultaneous triangularization
assumption.

## Main results

* `Matrix.isGreatest_finrank_squareZero_subspace`: the largest dimension is $\lfloor n^2/4\rfloor$.
-/

public section

namespace Matrix

open Module

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Weight := Lex (ℤ × ℤ)
private def tag (i : Fin n) : Weight := toLex ((i.val : ℤ), (i.val : ℤ)^2)
private def wt (i j : Fin n) : Weight := tag i - tag j

-- The first component gives the difference of indices; the second then determines their sum.
private theorem distinct_weight {i j p q : Fin n} (h : wt i j = wt p q) (hn : i ≠ j) :
    i = p ∧ j = q := by
  have h₁ := congrArg (fun t : Weight ↦ (ofLex t).1) h
  have h₂ := congrArg (fun t : Weight ↦ (ofLex t).2) h
  change (i.val : ℤ) - j.val = (p.val : ℤ) - q.val at h₁
  change (i.val : ℤ)^2 - (j.val : ℤ)^2 = (p.val : ℤ)^2 - (q.val : ℤ)^2 at h₂
  have hne : (i.val : ℤ) - j.val ≠ 0 := sub_ne_zero.mpr fun he ↦ hn (Fin.ext (by exact_mod_cast he))
  rw [sq_sub_sq, sq_sub_sq, ← h₁] at h₂
  have hsum := mul_right_cancel₀ hne h₂
  constructor <;> apply Fin.ext <;> omega

private theorem chain_weight (i j k : Fin n) : wt i j + wt j k = wt i k := by
  unfold wt; abel

private def Leading (M : Mat n) (i j : Fin n) : Prop :=
  M i j ≠ 0 ∧ ∀ p q, M p q ≠ 0 → wt p q ≤ wt i j

private theorem exists_leading {M : Mat n} (hm : M ≠ 0) : ∃ i j, Leading M i j := by
  classical
  let S := Finset.univ.filter (fun p : Fin n × Fin n ↦ M p.1 p.2 ≠ 0)
  have hs : S.Nonempty := by
    by_contra! h; apply hm; ext i j
    by_contra hc
    exact (Finset.notMem_empty (i, j)) (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  obtain ⟨⟨i,j⟩, hm, hmax⟩ := S.exists_max_image (fun p ↦ wt p.1 p.2) hs
  exact ⟨i, j, (Finset.mem_filter.mp hm).2, fun p q hpq ↦
    hmax (p,q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩)⟩

private theorem leading_offDiag {M : Mat n} {i j : Fin n} (h : Leading M i j) (hm : M ^ 2 = 0) :
    i ≠ j := by
  rintro rfl
  have h0 : wt i i = 0 := sub_self _
  have diag : (M*M) i i = M i i * M i i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk
      by_contra hh
      obtain ⟨hik,hki⟩ := mul_ne_zero_iff.mp hh
      have ha := h.2 _ _ hik; have hb := h.2 _ _ hki
      rw [h0] at ha hb
      have eqw : wt i k = wt i i := by
        rw [h0]; apply le_antisymm ha
        calc 0 = wt i k + wt k i := (h0 ▸ chain_weight i k i).symm
             _ ≤ wt i k + 0 := add_le_add_right hb _
             _ = _ := add_zero _
      exact hk ((distinct_weight eqw hk.symm).2)
    · simp
  rw [sq] at hm
  have hh : (M*M) i i = 0 := congrFun (congrFun hm i) i
  rw [diag] at hh; exact h.1 (mul_self_eq_zero.mp hh)

-- In the (i,k) entry, only the highest-weight factors can contribute to weight wt(i,k).
-- For AB there is a single such term, while for BA there is none since i ≠ j.
private theorem no_path {A B : Mat n} {i j k : Fin n} (ha : Leading A i j) (hb : Leading B j k)
    (hij : i ≠ j) (hjk : j ≠ k) (hab : A * B + B * A = 0) : False := by
  have saturate {s t u v : Weight} (hs : s ≤ u) (ht : t ≤ v) (h : s+t = u+v) : s = u ∧ t = v := by
    constructor
    · exact le_antisymm hs (le_of_not_gt fun hlt ↦ (add_lt_add_of_lt_of_le hlt ht).ne h)
    · exact le_antisymm ht (le_of_not_gt fun hlt ↦ (add_lt_add_of_le_of_lt hs hlt).ne h)
  have prod₁ : (A * B) i k = A i j * B j k := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro l _ hlj; by_contra hn
      obtain ⟨hal,hbl⟩ := mul_ne_zero_iff.mp hn
      have e := saturate (ha.2 _ _ hal) (hb.2 _ _ hbl) ((chain_weight i l k).trans
        (chain_weight i j k).symm)
      exact hlj ((distinct_weight e.1.symm hij).2.symm)
    · simp
  have prod₂ : (B * A) i k = 0 := by
    rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro l _; by_contra hn
    obtain ⟨hbl,hal⟩ := mul_ne_zero_iff.mp hn
    have e := saturate (hb.2 _ _ hbl) (ha.2 _ _ hal) (by
      rw [chain_weight, add_comm (wt j k), chain_weight])
    exact hij (distinct_weight e.1.symm hjk).1.symm
  have hh := congrFun (congrFun hab i) k
  change (A * B) i k + (B * A) i k = 0 at hh
  rw [prod₁, prod₂, add_zero] at hh; exact (mul_ne_zero ha.1 hb.1) hh

private theorem upper (V : Submodule ℂ (Mat n)) (h : ∀ M ∈ V, M ^ 2 = 0) :
    finrank ℂ V ≤ n^2 / 4 := by
  classical
  let S (i : Fin n) := ∃ (A : Mat n), A ∈ V ∧ ∃ j, Leading A i j
  have target {A : Mat n} (hA : A ∈ V) {i j : Fin n} (ha : Leading A i j) : ¬ S j := by
    rintro ⟨B, hB, k, hb⟩
    have hab : A * B + B * A = 0 := by
      have e := h (A+B) (V.add_mem hA hB)
      have e' : (A+B)^2 = A^2 + (A * B + B * A) + B^2 := by noncomm_ring
      simpa only [e', h A hA, h B hB, zero_add, add_zero] using e
    exact no_path ha hb (leading_offDiag ha (h _ hA)) (leading_offDiag hb (h _ hB)) hab
  let res : V →ₗ[ℂ] ({i // S i} × {j // ¬ S j} → ℂ) :=
    { toFun := fun A p ↦ A.val p.1 p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hin : Function.Injective res := by
    apply LinearMap.ker_eq_bot.mp; rw [Submodule.eq_bot_iff]; intro A hA
    by_contra hz
    obtain ⟨i,j,ha⟩ := exists_leading (M := A.val) (fun he ↦ hz (Subtype.ext he))
    exact ha.1 (congrFun (show res A = 0 from hA)
      (⟨i, A.val, A.property, j, ha⟩, ⟨j, target A.property ha⟩))
  have hle := LinearMap.finrank_le_finrank_of_injective hin
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_fin] at hle
  have hc : Fintype.card {i // S i} ≤ n := (Fintype.card_subtype_le S).trans_eq (Fintype.card_fin _)
  apply hle.trans; apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  let r := Fintype.card {i // S i}; change r * (n-r) * 4 ≤ n^2
  have hn : r + (n-r) = n := Nat.add_sub_of_le hc
  nlinarith [sq_nonneg ((r : ℤ) - (↑(n-r) : ℤ))]

/-- **Balanced square-zero corner.** For complex matrices of order $n$, take the first
$\lfloor n/2\rfloor$ rows and the complementary columns. This subspace consists of matrices
supported on that rectangular block. -/
@[expose] def balancedSquareZeroCorner (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | ∀ i j, ¬ (i.val < n / 2 ∧ ¬ j.val < n / 2) → A i j = 0}
  zero_mem' := by simp
  add_mem' := fun hA hB i j hij ↦ by simp [Matrix.add_apply, hA i j hij, hB i j hij]
  smul_mem' := fun c A hA i j hij ↦ by simp [Matrix.smul_apply, hA i j hij]

private theorem half_product (n : ℕ) : n / 2 * (n - n / 2) = n^2 / 4 := by
  let k := n / 2
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn : n = k + k := by dsimp only [k]; omega
    change k * (n-k) = n^2 / 4
    rw [hn, Nat.add_sub_cancel]; rw [show (k+k)^2 = k*k*4 by ring, Nat.mul_div_cancel _ (by decide)]
  · have hn : n = k + k + 1 := by dsimp only [k]; omega
    change k * (n-k) = n^2 / 4
    have hsub : n-k = k+1 := by omega
    rw [hsub, hn, show (k+k+1)^2 = 1 + k*(k+1)*4 by ring, Nat.add_mul_div_right _ _ (by decide)]
    simp

/-- **Attainment by the balanced corner.** The space of complex matrices supported on the
upper-right $\lfloor n/2\rfloor\times\lceil n/2\rceil$ block has dimension $\lfloor n^2/4\rfloor$,
and every member has square zero. -/
theorem balancedSquareZeroCorner_attains (n : ℕ) :
    finrank ℂ (balancedSquareZeroCorner n) = n ^ 2 / 4 ∧
      ∀ A ∈ balancedSquareZeroCorner n, A ^ 2 = 0 := by
  classical
  let S (i : Fin n) := i.val < n / 2
  let D := {i // S i} × {j // ¬ S j}
  let e : balancedSquareZeroCorner n ≃ₗ[ℂ] (D → ℂ) :=
    { toFun := fun A p ↦ A.val p.1 p.2
      invFun := fun x ↦ ⟨.of fun i j ↦ if h : S i ∧ ¬ S j then x (⟨i,h.1⟩,⟨j,h.2⟩) else 0,
        fun i j h ↦ dite_eq_right h⟩
      left_inv := by
        intro A; apply Subtype.ext; apply Matrix.ext; intro i j
        change (if h : S i ∧ ¬ S j then A.val i j else 0) = A.val i j
        split_ifs with h
        · rfl
        · exact (A.property i j h).symm
      right_inv := by intro x; funext p; simp [p.1.property, p.2.property]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  constructor
  · rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_subtype_compl,
      Fintype.card_fin, show Fintype.card {i // S i} = n / 2 from
        Fintype.card_fin_lt_of_le (Nat.div_le_self _ _), half_product]
  · intro A hA; rw [sq]; apply Matrix.ext; intro i j; rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro k _; by_cases hk : S k
    · rw [hA i k (fun h ↦ h.2 hk), zero_mul]
    · rw [hA k j (fun h ↦ hk h.1), mul_zero]

/-- **Maximum dimension of a square-zero matrix space.** Among complex linear subspaces of
$n\times n$ matrices in which every matrix squares to zero, the largest dimension is
$\lfloor n^2/4\rfloor$. No condition is imposed on products of distinct members.

Source: S. Calamai and E. Rubei, *On the dimension of affine subspaces of nilpotent matrices*,
Linear Algebra Appl. 752 (2027), 152–170, [DOI](https://doi.org/10.1016/j.laa.2026.08.015);
read in [arXiv:2508.06653v3](https://arxiv.org/pdf/2508.06653v3), §1, p. 2, paragraph before
Theorem 1.3, where they attribute a result on spaces of nilindex at most two and rank at most
$r$ to Sweet and MacDougall. Specialized to $K=\mathbb C$ and $r=\lfloor n/2\rfloor$ (a rank cap
that holds automatically, since the image of a square-zero matrix lies in its kernel), it gives
the maximum dimension $r(n-r)=\lfloor n^2/4\rfloor$. -/
theorem isGreatest_finrank_squareZero_subspace (n : ℕ) :
    IsGreatest {d : ℕ | ∃ V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ),
      (∀ M ∈ V, M ^ 2 = 0) ∧ finrank ℂ V = d} (n^2 / 4) := by
  obtain ⟨hd, hz⟩ := balancedSquareZeroCorner_attains n
  exact ⟨⟨_, hz, hd⟩, fun d ⟨V, hV, he⟩ ↦ he ▸ upper V hV⟩

end Matrix
