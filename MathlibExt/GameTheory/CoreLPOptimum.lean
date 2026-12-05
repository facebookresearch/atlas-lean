/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ApproximateCore
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.GameTheory.CoreDualCertificate

/-!
# Attained optima of the cost-core linear programs

For a normalized real cost game `c` on a finite player type, the primal program maximizes the
total of unrestricted real shares `x` subject to `∑ i ∈ S, x i ≤ c(S)` for every coalition `S`,
and the dual program minimizes the weighted cost `∑ S, w S * c(S)` over balanced nonnegative
coalition weights `w`. Both programs have optimal solutions with the same objective value.
Shares are not assumed nonnegative, costs may have either sign, the empty coalition's weight
is fixed at zero, and the common optimum may be strictly below the grand-coalition cost, in
which case the full-budget primal is infeasible.

The proof writes each free share as a difference `x i = z (inl i) - z (inr i)` of nonnegative
coordinates and applies strong linear programming duality. The dual inequality on the two copies
of a player's column gives coverage at least one and at most one.

Source: K. Jain and M. Mahdian, “Cost Sharing,” in *Algorithmic Game Theory*, Cambridge
University Press (2007), §15.2.1, linear programs (15.1) and (15.2).
-/

public section

namespace MathlibExt.GameTheory.ApproximateCore

open Finset Matrix ShapleyValue

/-- Strong linear programming duality on arbitrary finite row and column types, transported
from `Fin` coordinates along `Fintype.equivFin`. -/
private theorem strong_duality_fintype {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (hfeas : ∃ x : n → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ j, (A *ᵥ x) j ≤ b j)
    (hbdd : ∃ M : ℝ, ∀ x : n → ℝ, (∀ i, 0 ≤ x i) → (∀ j, (A *ᵥ x) j ≤ b j) → c ⬝ᵥ x ≤ M) :
    ∃ (x : n → ℝ) (y : m → ℝ), (∀ i, 0 ≤ x i) ∧ (∀ j, (A *ᵥ x) j ≤ b j) ∧
      (∀ j, 0 ≤ y j) ∧ (∀ i, c i ≤ (Aᵀ *ᵥ y) i) ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  let em := Fintype.equivFin m
  let en := Fintype.equivFin n
  let A' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ := A.submatrix em.symm en.symm
  have hmul (x : n → ℝ) (j) : (A' *ᵥ (x ∘ en.symm)) j = (A *ᵥ x) (em.symm j) := by
    simp only [A', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact en.symm.sum_comp (fun k => A (em.symm j) k * x k)
  have hmulT (y : m → ℝ) (i) : (A'ᵀ *ᵥ (y ∘ em.symm)) i = (Aᵀ *ᵥ y) (en.symm i) := by
    simp only [A', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact em.symm.sum_comp (fun k => A k (en.symm i) * y k)
  have hdotn (u v : n → ℝ) : (u ∘ en.symm) ⬝ᵥ (v ∘ en.symm) = u ⬝ᵥ v :=
    en.symm.sum_comp (fun i => u i * v i)
  have hdotm (u v : m → ℝ) : (u ∘ em.symm) ⬝ᵥ (v ∘ em.symm) = u ⬝ᵥ v :=
    em.symm.sum_comp (fun i => u i * v i)
  have hback (v : Fin (Fintype.card n) → ℝ) : (v ∘ en) ∘ en.symm = v := by
    funext i
    simp
  obtain ⟨x₀, hx₀, hAx₀⟩ := hfeas
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨x', y', hx', hAx', hy', hAy', hxy⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality A'
      (b ∘ em.symm) (c ∘ en.symm) ⟨x₀ ∘ en.symm, fun i => hx₀ _, fun j => by
        rw [hmul]; exact hAx₀ _⟩
      ⟨M, fun x hx hAx => by
        have hx_eq : (x ∘ en) ∘ en.symm = x := hback x
        rw [← hx_eq, hdotn]
        refine hM _ (fun i => hx _) (fun j => ?_)
        have := hAx (em j)
        rwa [← hx_eq, hmul, Equiv.symm_apply_apply, Function.comp_apply,
          Equiv.symm_apply_apply] at this⟩
  have hx_eq : (x' ∘ en) ∘ en.symm = x' := hback x'
  have hy_eq : (y' ∘ em) ∘ em.symm = y' := by
    funext i
    simp
  refine ⟨x' ∘ en, y' ∘ em, fun i => hx' _, fun j => ?_, fun j => hy' _, fun i => ?_, ?_⟩
  · have := hAx' (em j)
    rwa [← hx_eq, hmul, Equiv.symm_apply_apply, Function.comp_apply,
      Equiv.symm_apply_apply] at this
  · have := hAy' (en i)
    rwa [← hy_eq, hmulT, Equiv.symm_apply_apply, Function.comp_apply,
      Equiv.symm_apply_apply] at this
  · rw [← hdotn, ← hdotm, hx_eq, hy_eq]
    exact hxy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Optimal primal and dual solutions of (15.1)–(15.2) exist.** For every normalized real cost
game `c` on a finite player type there are real shares `x`, of any sign, that overcharge no
coalition, and balanced weights `w`, with `∑ i, x i = ∑ S, w S * c(S)`. By weak duality
(`IsBalancedWeights.total_le_weightedCost`) `x` maximizes the total and `w` minimizes the
weighted cost. The common value may be below `c(N)`.

Source: Jain and Mahdian (2007), §15.2.1, linear programs (15.1) and (15.2). -/
theorem exists_costShares_balancedWeights_total_eq (c : CoopGame ι) :
    ∃ (x : ι → ℝ) (w : Finset ι → ℝ), (∀ S : Finset ι, (∑ i ∈ S, x i) ≤ c.charFun ↑S) ∧
      IsBalancedWeights w ∧ (∑ i, x i) = ∑ S, w S * c.charFun ↑S := by
  classical
  -- Column `inl i` carries the positive part of player `i`'s share, `inr i` the negative part.
  let A : Matrix (Finset ι) (ι ⊕ ι) ℝ := fun S k =>
    match k with
    | .inl i => if i ∈ S then 1 else 0
    | .inr i => if i ∈ S then -1 else 0
  let b : Finset ι → ℝ := fun S => c.charFun ↑S
  let obj : ι ⊕ ι → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  let share (z : ι ⊕ ι → ℝ) (i : ι) : ℝ := z (.inl i) - z (.inr i)
  have hA (z : ι ⊕ ι → ℝ) (S : Finset ι) : (A *ᵥ z) S = ∑ i ∈ S, share z i := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, share, ite_mul, one_mul,
      neg_one_mul, zero_mul, Finset.sum_ite_mem, univ_inter, sub_eq_add_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hobj (z : ι ⊕ ι → ℝ) : obj ⬝ᵥ z = ∑ i, share z i := by
    simp only [dotProduct, Fintype.sum_sum_type, obj, Sum.elim_inl, Sum.elim_inr, one_mul,
      neg_one_mul, share, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hcov (y : Finset ι → ℝ) (i : ι) :
      (Aᵀ *ᵥ y) (.inl i) = ∑ S ∈ univ.filter (fun S => i ∈ S), y S ∧
        (Aᵀ *ᵥ y) (.inr i) = -∑ S ∈ univ.filter (fun S => i ∈ S), y S := by
    have h1 : (Aᵀ *ᵥ y) (.inl i) = ∑ S ∈ univ.filter (fun S => i ∈ S), y S := by
      change ∑ S, A S (.inl i) * y S = _
      simp only [A, Finset.sum_filter, ite_mul, one_mul, zero_mul]
    refine ⟨h1, ?_⟩
    rw [← h1]
    change ∑ S, A S (.inr i) * y S = -∑ S, A S (.inl i) * y S
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [A]
    split <;> ring
  -- A sufficiently negative uniform share is feasible.
  let K : ℝ := ∑ S : Finset ι, |c.charFun ↑S|
  have hfeas : ∃ z : ι ⊕ ι → ℝ, (∀ k, 0 ≤ z k) ∧ ∀ S, (A *ᵥ z) S ≤ b S := by
    have hK : 0 ≤ K := Finset.sum_nonneg fun S _ => abs_nonneg _
    refine ⟨Sum.elim (fun _ => 0) (fun _ => K), fun k => ?_, fun S => ?_⟩
    · cases k <;> simp [hK]
    · rw [hA]
      simp only [share, Sum.elim_inl, Sum.elim_inr, zero_sub, Finset.sum_const, nsmul_eq_mul,
        mul_neg, b]
      rcases S.eq_empty_or_nonempty with rfl | hS
      · simp [c.empty]
      · have hcard : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
        have hle : |c.charFun ↑S| ≤ K :=
          Finset.single_le_sum (f := fun S : Finset ι => |c.charFun ↑S|)
            (fun T _ => abs_nonneg _) (mem_univ S)
        have := neg_abs_le (c.charFun ↑S)
        nlinarith
  -- The grand-coalition row bounds the objective.
  have hbdd : ∃ M : ℝ, ∀ z : ι ⊕ ι → ℝ, (∀ k, 0 ≤ z k) → (∀ S, (A *ᵥ z) S ≤ b S) →
      obj ⬝ᵥ z ≤ M := by
    refine ⟨c.charFun Set.univ, fun z _ hz => ?_⟩
    have := hz univ
    rw [hA, ← hobj] at this
    simpa [b] using this
  obtain ⟨z, y, _, hAz, hy, hAy, hzy⟩ := strong_duality_fintype A b obj hfeas hbdd
  refine ⟨share z, fun S => if S = ∅ then 0 else y S, fun S => ?_, ⟨by simp, fun S => ?_,
    fun i => ?_⟩, ?_⟩
  · simpa [hA, b] using hAz S
  · split <;> simp [hy]
  · have hrw : ∑ S ∈ univ.filter (fun S => i ∈ S), (if S = ∅ then 0 else y S) =
        ∑ S ∈ univ.filter (fun S => i ∈ S), y S := by
      refine Finset.sum_congr rfl fun S hS => ?_
      simp [Finset.ne_empty_of_mem (Finset.mem_filter.mp hS).2]
    obtain ⟨h1, h2⟩ := hcov y i
    have hp := hAy (.inl i)
    have hn := hAy (.inr i)
    rw [h1] at hp
    rw [h2] at hn
    simp only [obj, Sum.elim_inl, Sum.elim_inr] at hp hn
    rw [hrw]
    linarith
  · rw [← hobj, hzy]
    simp only [dotProduct, b]
    refine Finset.sum_congr rfl fun S _ => ?_
    split
    · next h => subst h; simp [c.empty]
    · ring

/-- **The cost-core linear programs attain a common optimum.** For every normalized real cost
game `c` on a finite player type, one value `v` is both the greatest total `∑ i, x i` of real
shares, of any sign, with `∑ i ∈ S, x i ≤ c(S)` for every coalition `S`, and the least weighted
cost `∑ S, w S * c(S)` over balanced weights `w`. The value may lie strictly below `c(N)`.

Source: Jain and Mahdian (2007), §15.2.1, linear programs (15.1) and (15.2). -/
theorem costCoreLP_optimum_attained (c : CoopGame ι) :
    ∃ v : ℝ,
      IsGreatest {t | ∃ x : ι → ℝ, (∀ S : Finset ι, (∑ i ∈ S, x i) ≤ c.charFun ↑S) ∧
        t = ∑ i, x i} v ∧
      IsLeast {t | ∃ w : Finset ι → ℝ, IsBalancedWeights w ∧
        t = ∑ S, w S * c.charFun ↑S} v := by
  obtain ⟨x, w, hx, hw, hxw⟩ := exists_costShares_balancedWeights_total_eq c
  refine ⟨∑ i, x i, ⟨⟨x, hx, rfl⟩, ?_⟩, ⟨⟨w, hw, hxw⟩, ?_⟩⟩
  · rintro t ⟨x', hx', rfl⟩
    rw [hxw]
    exact hw.total_le_weightedCost c x' hx'
  · rintro t ⟨w', hw', rfl⟩
    exact hw'.total_le_weightedCost c x hx

end MathlibExt.GameTheory.ApproximateCore
