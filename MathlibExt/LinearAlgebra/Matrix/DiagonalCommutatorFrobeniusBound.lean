/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sharp Frobenius norm bound for diagonal commutators

The correction to the product of the squared Frobenius norms depends on the largest
**off-diagonal** entry of the second matrix. Large squared gaps in the diagonal of the first
matrix form a star, which bounds their total contribution.
-/

open Finset
open scoped Matrix.Norms.Frobenius NNReal

namespace Matrix.DiagonalCommutator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def mass (d : ι → ℝ) := ∑ i, d i ^ 2

private def gap (d : ι → ℝ) (i j : ι) := (d i - d j) ^ 2
omit [Fintype ι] [DecidableEq ι] in
private lemma gap_comm (d : ι → ℝ) (i j : ι) : gap d i j = gap d j i := by unfold gap; ring
omit [DecidableEq ι] in
private lemma subset_mass (d : ι → ℝ) (s : Finset ι) : ∑ i ∈ s, d i ^ 2 ≤ mass d :=
  Finset.sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ ↦ sq_nonneg _)

omit [DecidableEq ι] in
private lemma star [Nonempty ι] (d : ι → ℝ) :
    ∃ c : ι, ∀ i j, mass d < gap d i j → i = c ∨ j = c := by
  classical
  let E := fun i j ↦ mass d < gap d i j ∧ 0 < d i ∧ d j < 0
  have pos : 0 ≤ mass d := sum_nonneg fun _ _ ↦ sq_nonneg _
  have orient {i j} (h : mass d < gap d i j) : E i j ∨ E j i := by
    have ne : i ≠ j := fun he ↦ by subst j; simp [gap] at h; linarith
    have htwo := subset_mass d {i, j}; rw [sum_insert (by simpa using ne), sum_singleton] at htwo
    have hn : d i * d j < 0 := by unfold gap at h; nlinarith
    rcases mul_neg_iff.mp hn with h₁ | h₁
    · exact Or.inl ⟨h, h₁⟩
    · exact Or.inr ⟨(gap_comm d i j ▸ h), h₁.2, h₁.1⟩
  -- Two disjoint exceptional pairs would together use more than the total mass.
  have intersect {i j u v} (h : E i j) (g : E u v) : i = u ∨ j = v := by
    by_contra! hn
    obtain ⟨hij, ip, jn⟩ := h
    obtain ⟨huv, up, vn⟩ := g
    have sep {a b : ι} (ha : 0 < d a) (hb : d b < 0) : a ≠ b := fun e ↦ by subst b; linarith
    have s := subset_mass d {i, j, u, v}
    rw [sum_insert (by simp [hn.1, sep ip jn, sep ip vn]),
      sum_insert (by simp [(sep up jn).symm, hn.2]), sum_insert (by simp [sep up vn]),
      sum_singleton] at s
    unfold gap at hij huv
    nlinarith [sq_nonneg (d i + d j), sq_nonneg (d u + d v)]
  by_cases empty : ¬∃ i j, E i j
  · exact ⟨Classical.arbitrary ι, fun i j h ↦ (orient h).elim (fun e ↦ (empty ⟨i, j, e⟩).elim)
        (fun e ↦ (empty ⟨j, i, e⟩).elim)⟩
  obtain ⟨a, b, hab⟩ := Classical.not_not.mp empty
  have shared : ∃ c, ∀ i j, E i j → i = c ∨ j = c := by
    by_cases all : ∀ i j, E i j → i = a
    · exact ⟨a, fun i j h ↦ Or.inl (all i j h)⟩
    · push Not at all
      obtain ⟨u, v, huv, hua⟩ := all
      have ev := (intersect huv hab).resolve_left hua
      subst v
      refine ⟨b, fun i j h ↦ Or.inr ?_⟩
      rcases intersect h hab with ei | ej
      · exact (intersect h huv).resolve_left (ei ▸ hua.symm)
      · exact ej
  obtain ⟨c, hc⟩ := shared
  exact ⟨c, fun i j h ↦ (orient h).elim (hc i j) (fun e ↦ (hc j i e).symm)⟩

private def excess (d : ι → ℝ) (c j : ι) := max 0 (gap d c j - mass d)

omit [DecidableEq ι] in
private lemma leaf_sum (d : ι → ℝ) (c : ι) : ∑ j, excess d c j ≤ mass d := by
  classical
  let L := univ.filter fun j ↦ mass d < gap d c j
  have hL (j : ι) : j ∈ L ↔ mass d < gap d c j := by simp [L]
  have hcn : c ∉ L := by
    rw [hL]; simp [gap, mass, sum_nonneg fun i (_ : i ∈ univ) ↦ sq_nonneg (d i)]
  let s := ∑ i ∈ L, d i
  let Q := ∑ i ∈ L, d i ^ 2
  let m : ℝ := L.card
  have hQ : d c ^ 2 + Q ≤ mass d := by simpa [sum_insert hcn, Q] using subset_mass d (insert c L)
  -- Cauchy–Schwarz on the leaves bounds the sum of their excess gaps.
  have cs : s ^ 2 ≤ m * Q := by
    simpa [s, m, Q] using (sq_sum_le_card_mul_sum_sq (s := L) (f := d))
  have id : ∑ j ∈ L, gap d c j = m * d c ^ 2 - 2 * d c * s + Q := by
    simp only [gap, sub_sq, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const,
      nsmul_eq_mul, Q, s, m]
  have eq : ∑ j, excess d c j = ∑ j ∈ L, (gap d c j - mass d) := by
    rw [← sum_subset (s₁ := L) (s₂ := univ) (subset_univ L) (fun j _ hn ↦ by
      exact max_eq_left (sub_nonpos.mpr (le_of_not_gt (mt (hL j).mpr hn))))]
    exact sum_congr rfl fun j hj ↦ max_eq_right (sub_nonneg.mpr ((hL j).mp hj).le)
  rw [eq, sum_sub_distrib, id, sum_const, nsmul_eq_mul]; change _ - m * mass d ≤ _
  have nonneg : 0 ≤ m := Nat.cast_nonneg _
  nlinarith [sq_nonneg (d c + s), mul_nonneg (by linarith : 0 ≤ m + 1) (sub_nonneg.mpr hQ)]

omit [DecidableEq ι] in
private lemma weighted (d : ι → ℝ) (a : ι → ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, a i j ≤ M) :
    ∑ i, ∑ j, gap d i j * a i j ≤ mass d * ((∑ i, ∑ j, a i j) + 2 * M) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp [mass]
  | inr h =>
    obtain ⟨c, hc⟩ := star d
    let e := fun i ↦ excess d c i * M
    have en (i : ι) : 0 ≤ e i := mul_nonneg (le_max_left ..) hM
    have es : ∑ i, e i ≤ mass d * M := by
      simpa only [e, Finset.sum_mul] using mul_le_mul_of_nonneg_right (leaf_sum d c) hM
    -- Charge each orientation of an exceptional pair to the unique edge at the center.
    have pt (i j : ι) : gap d i j * a i j ≤ mass d * a i j +
        (if i = c then e j else 0) + (if j = c then e i else 0) := by
      by_cases h : mass d < gap d i j
      · have bp : (gap d i j - mass d) * a i j ≤ (gap d i j - mass d) * M :=
          mul_le_mul_of_nonneg_left (hb i j) (sub_nonneg.mpr h.le)
        obtain rfl | rfl := hc i j h
        · have he : e j = (gap d i j - mass d) * M := by
            simp only [e, excess, max_eq_right (sub_nonneg.mpr h.le)]
          rw [ite_eq_left rfl, he]; split_ifs <;> nlinarith [en i]
        · have he : e i = (gap d i j - mass d) * M := by
            change max 0 (gap d j i - mass d) * M = _
            rw [gap_comm d j i, max_eq_right (sub_nonneg.mpr h.le)]
          rw [ite_eq_left rfl, he]; split_ifs <;> nlinarith [en j]
      · have bound := mul_le_mul_of_nonneg_right (le_of_not_gt h) (ha i j)
        split_ifs <;> linarith [en i, en j]
    apply (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ pt i j).trans
    simp only [sum_add_distrib, ← mul_sum]
    have ez : ∑ i, ∑ j, (if i = c then e j else 0) = ∑ j, e j := by rw [sum_comm]; simp
    rw [ez]; simp; nlinarith

private lemma fro_sq (A : Matrix ι ι ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private noncomputable def offMax (A : Matrix ι ι ℝ) : ℝ≥0 :=
  (univ : Finset (ι × ι)).sup fun ij ↦ if ij.1 = ij.2 then 0 else ‖A ij.1 ij.2‖₊

private lemma bound (d : ι → ℝ) (Y : Matrix ι ι ℝ) :
    ‖diagonal d * Y - Y * diagonal d‖ ^ 2 ≤
      ‖diagonal d‖ ^ 2 * (‖Y‖ ^ 2 + 2 * (offMax Y : ℝ) ^ 2) := by
  classical
  let a := fun i j ↦ if i = j then 0 else (Y i j) ^ 2
  let M := (offMax Y : ℝ) ^ 2
  have ha (i j : ι) : 0 ≤ a i j := by dsimp [a]; split_ifs <;> positivity
  have hb (i j : ι) : a i j ≤ M := by
    by_cases hij : i = j
    · simp [a, hij, M]
    · have hnn := Finset.le_sup (s := (univ : Finset (ι × ι)))
        (f := fun ij ↦ if ij.1 = ij.2 then 0 else ‖Y ij.1 ij.2‖₊) (mem_univ (i, j))
      have hnorm : |Y i j| ≤ (offMax Y : ℝ) := by
        exact_mod_cast (by simpa [hij, offMax] using hnn : ‖Y i j‖₊ ≤ offMax Y)
      simp only [a, ite_eq_right hij, M, ← sq_abs (Y i j)]; gcongr
  have left : ‖diagonal d * Y - Y * diagonal d‖ ^ 2 = ∑ i, ∑ j, gap d i j * a i j := by
    rw [fro_sq]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, gap, a]
    split_ifs with e
    · subst j; ring
    · ring
  have diagonal_sq : ‖diagonal d‖ ^ 2 = mass d := by
    rw [fro_sq]; simp [diagonal_apply, mass, ite_pow]
  have yy : ∑ i, ∑ j, a i j ≤ ‖Y‖ ^ 2 := by
    rw [fro_sq]; apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
    dsimp [a]; split_ifs <;> simp [sq_nonneg]
  rw [left, diagonal_sq]
  apply (weighted d a M (sq_nonneg _) ha hb).trans
  exact mul_le_mul_of_nonneg_left (add_le_add yy le_rfl) (sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma sharp {C : ℝ} (h : ∀ d : Fin 2 → ℝ, ∀ Y : Matrix (Fin 2) (Fin 2) ℝ,
    ‖diagonal d * Y - Y * diagonal d‖ ^ 2 ≤ ‖diagonal d‖ ^ 2 * (‖Y‖ ^ 2 + C * (offMax Y : ℝ) ^ 2)) :
    2 ≤ C := by
  let d : Fin 2 → ℝ := ![1, -1]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1;1, 0]
  have hsup : offMax Y = 1 := by
    apply le_antisymm
    · refine Finset.sup_le ?_
      intro t _; rcases t with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> norm_num [Y]
    · have he := Finset.le_sup (s := (univ : Finset (Fin 2 × Fin 2)))
          (f := fun ij ↦ if ij.1 = ij.2 then (0 : ℝ≥0) else ‖Y ij.1 ij.2‖₊) (mem_univ (0, 1))
      exact le_trans (by norm_num [Y] : (1 : ℝ≥0) ≤ (if (0 : Fin 2) = 1 then 0 else ‖Y 0 1‖₊)) he
  have hc := h d Y
  rw [hsup, fro_sq, fro_sq, fro_sq] at hc
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hc
  norm_num [d, Y, Fin.sum_univ_two, diagonal_apply] at hc
  linarith

/-- **The optimal off-diagonal correction in Lu's Frobenius bound for a diagonal commutator.**

For a real diagonal matrix $D$ and an arbitrary real square matrix $Y$ of the same size, let
$b(Y)=\max_{i\ne j}|Y_{ij}|$, with maximum zero if there are no off-diagonal entries.
The least real constant $C$ valid in every dimension in the inequality
$$\|DY-YD\|_F^2\le \|D\|_F^2\bigl(\|Y\|_F^2+C b(Y)^2\bigr)$$
is $2$. Here $\|\cdot\|_F$ denotes the Frobenius norm, not the operator norm.

Source: Z. Lu, *Remarks on the Böttcher–Wenzel inequality*, Linear Algebra and its
Applications 436 (2012), no. 7, 2531–2535, [DOI](https://doi.org/10.1016/j.laa.2011.09.016),
read in [arXiv:1106.1827v3](https://arxiv.org/pdf/1106.1827v3#page=3), Theorem 2, (7),
pp. 3–4, for the upper bound. Optimality of the coefficient and the case $n\le1$, where
$b(Y)=0$, are proved here. -/
public theorem least_constant :
    let b := fun {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) ↦
      (univ : Finset (Fin n × Fin n)).sup fun ij ↦ if ij.1 = ij.2 then 0 else ‖Y ij.1 ij.2‖₊
    IsLeast {C : ℝ | ∀ (n : ℕ) (d : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ),
      ‖diagonal d * Y - Y * diagonal d‖ ^ 2 ≤
        ‖diagonal d‖ ^ 2 * (‖Y‖ ^ 2 + C * (b Y : ℝ) ^ 2)} 2 := by
  intro b
  exact ⟨fun _ d Y ↦ bound d Y, fun _ h ↦ sharp (h 2)⟩

end Matrix.DiagonalCommutator
