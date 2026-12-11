/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.AbsorptionProbability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import MathlibExt.Analysis.CoupledBoundaryStability
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The death-birth jump chain on a star

`m` counts leaves, so `N = m + 1` counts all vertices. The Boolean records whether the centre is
mutant. A state-changing update either flips the centre or moves the leaf count one step. The
common factor from the death lottery cancels when conditioning on such an update.
-/

@[expose] public section

noncomputable section

open Finset Filter Matrix

namespace StarGraphFixation

/-- With `m` leaves the grid spacing is `1/(m+1)`.
Sources: da Silva and Souza, arXiv:2209.04572v2, §2.2. -/
def mesh (m : ℕ) : ℝ := 1 / (m + 1 : ℝ)

/-- Given real mesh `z`, competing weights `z s` and `w`, take the fraction `z s/(w+z s)`.
Division by zero is totalized to zero; this is a probability for nonnegative weights of positive
sum.
Sources: da Silva and Souza, arXiv:2209.04572v2, equation (3). -/
def flipFraction (z s w : ℝ) : ℝ := z * s / (w + z * s)

/-- On the grid `x=kz`, the relative birth and death fitnesses are `1+zψ₁` and `1+zψ₂`.
With mutant centre evaluate these at `t=(k+1)z`, otherwise at `t=kz`. Write `B,D` for these
fitnesses and `W=1-z+xzψ₁(t)`. The centre-flip coefficients are `zD/(W+zD)` for a mutant centre
and `zB/(DW+zB)` for a resident centre. These are conditional probabilities on nonabsorbing rows
with `z=1/N`, `N≥2`, and positive fitnesses. Division by zero elsewhere is totalized to zero.
Sources: da Silva and Souza, arXiv:2209.04572v2, §2.2, equations (1), (3). -/
def flip (ψ₁ ψ₂ : ℝ → ℝ) (z : ℝ) (b : Bool) (k : ℕ) : ℝ :=
  let x := (k : ℝ) * z
  let t := ((if b then k+1 else k : ℕ) : ℝ) * z
  let B := 1 + z * ψ₁ t
  let D := 1 + z * ψ₂ t
  let W := 1 - z + x * (z * ψ₁ t)
  if b then flipFraction z D W else flipFraction z B (D * W)

private def ix (m k : ℕ) : Fin (m+1) := ⟨min k m, by omega⟩

private def atom {X : Type*} [DecidableEq X] (a t : X) : ℝ := if t = a then 1 else 0

private def mix {X : Type*} [DecidableEq X] (q : ℝ) (a b t : X) : ℝ :=
  q * atom a t + (1-q) * atom b t

/-- For `m` leaves, the jump kernel on centre type and leaf count has two absorbing rows: resident
centre with zero mutant leaves and mutant centre with `m` mutant leaves. Else it flips the centre
with coefficient `flip` and, with complementary coefficient, increases the count for a mutant
centre or decreases it for a resident centre. It is a transition matrix when `m≥1` and the
relative birth and death fitnesses are positive on the frequency grid.
Sources: da Silva and Souza, arXiv:2209.04572v2, §2.2, matrix following equation (3). -/
def jumpMatrix (ψ₁ ψ₂ : ℝ → ℝ) (m : ℕ) : Matrix (Bool × Fin (m+1)) (Bool × Fin (m+1)) ℝ :=
  fun s t => if s.1 then
    if s.2.val < m then
      mix (flip ψ₁ ψ₂ (mesh m) true s.2.val) (false, s.2) (true, ix m (s.2.val+1)) t
    else atom (true, s.2) t
  else if 0 < s.2.val then
    mix (flip ψ₁ ψ₂ (mesh m) false s.2.val) (true, s.2) (false, ix m (s.2.val-1)) t
  else atom (false, s.2) t

/-- For a star with `m` leaves, from centre type `b` (`true` = mutant) and `k≤m` mutant leaves,
take the limit of the all-mutant entry of the powers of the jump matrix. For positive fitnesses
and `m≥1` this is the fixation probability. Indices `k>m` are truncated to `m`.
Sources: da Silva and Souza, arXiv:2209.04572v2, §2.2; the all-mutant state is absorbing. -/
def fixation (ψ₁ ψ₂ : ℝ → ℝ) (m : ℕ) (b : Bool) (k : ℕ) : ℝ :=
  limUnder atTop fun n : ℕ => (jumpMatrix ψ₁ ψ₂ m ^ n) (b, ix m k) (true, ix m m)

private theorem sum_mix {X : Type*} [Fintype X] [DecidableEq X] (q : ℝ) (a b : X) (f : X → ℝ) :
    ∑ t, mix q a b t * f t = q * f a + (1-q) * f b := by
  simp [mix, atom, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul]

private theorem mesh_pos (m : ℕ) : 0 < mesh m := by unfold mesh; positivity

private theorem last_mesh (m : ℕ) : (m : ℝ) * mesh m = 1 - mesh m := by
  unfold mesh
  field_simp
  ring

private theorem frac_mem {z s w : ℝ} (hz : 0 < z) (hs : 0 < s) (hw : 0 ≤ w) :
    flipFraction z s w ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : 0 < w + z * s := by positivity
  exact ⟨div_nonneg (mul_nonneg hz.le hs.le) hd.le, (div_le_one hd).mpr (by linarith)⟩

private theorem flip_mem {ψ₁ ψ₂ : ℝ → ℝ} {m k : ℕ} (hk : k ≤ m)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + mesh m * ψ₁ t ∧ 0 < 1 + mesh m * ψ₂ t)
    (b : Bool) : flip ψ₁ ψ₂ (mesh m) b k ∈ Set.Icc (0 : ℝ) 1 := by
  let z := mesh m
  let x := (k : ℝ) * z
  let t := ((if b then k+1 else k : ℕ) : ℝ) * z
  have hz := mesh_pos m
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hz.le
  have hxr : x ≤ 1 - z := (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hz.le).trans_eq
    (last_mesh m)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [t]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    · exact ⟨hx, by dsimp [x, z] at hxr; dsimp [z]; linarith⟩
    · constructor
      · exact mul_nonneg (by positivity) hz.le
      · change ((k : ℝ) + 1) * mesh m ≤ 1
        dsimp [x,z] at hxr; linarith only [hxr]
  obtain ⟨hB,hD⟩ := h t ht
  have hw : 0 ≤ 1 - z + x * (z * ψ₁ t) := by
    nlinarith [mul_nonneg hx hB.le]
  change (if b then flipFraction z _ _ else flipFraction z _ _) ∈ _
  split
  · exact frac_mem hz hD hw
  · exact frac_mem hz hB (mul_nonneg hD.le hw)

private theorem stochastic {ψ₁ ψ₂ : ℝ → ℝ} {m : ℕ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + mesh m * ψ₁ t ∧ 0 < 1 + mesh m * ψ₂ t) :
    jumpMatrix ψ₁ ψ₂ m ∈ rowStochastic ℝ _ := by
  rw [mem_rowStochastic_iff_sum]
  have hn {X : Type*} [DecidableEq X] (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (a b t : X) :
      0 ≤ mix q a b t := by
    obtain ⟨hq₀,hq₁⟩ := hq
    simp only [mix, atom]; split_ifs <;> nlinarith
  constructor
  · rintro ⟨b,i⟩ t
    have hq := flip_mem (Nat.le_of_lt_succ i.isLt) h b
    cases b <;> simp only [jumpMatrix, Bool.false_eq_true, ↓reduceIte] at * <;> split
    all_goals first | exact hn _ hq _ _ _ | simp [atom]; split_ifs <;> norm_num
  · rintro ⟨b,i⟩
    have hs (q : ℝ) (a c : Bool × Fin (m+1)) : ∑ t, mix q a c t = 1 := by
      simpa using sum_mix q a c (fun _ => 1)
    cases b <;> simp only [jumpMatrix, Bool.false_eq_true, ↓reduceIte] <;> split
    all_goals first | exact hs .. | simp [atom]

private theorem ends (ψ₁ ψ₂ : ℝ → ℝ) (m : ℕ) :
    jumpMatrix ψ₁ ψ₂ m (false, ix m 0) (false, ix m 0) = 1 ∧
    jumpMatrix ψ₁ ψ₂ m (true, ix m m) (true, ix m m) = 1 := by
  simp [jumpMatrix, ix, atom]

/-- **Exact backward equations and boundary values for the death-birth star.**
Assume the relative birth and death fitnesses `1+zψ₁(t),1+zψ₂(t)` are positive on `[0,1]`,
where `z=1/(m+1)` for `m` leaves. Extinction has value zero and fixation value one. From the
mutant-centre state at leaf count `k<m`, flip to the resident centre with coefficient `a=flip`
or increase the leaf count with coefficient `1-a`. From the resident-centre state at `k+1`,
flip with coefficient `d=flip` or decrease the count with coefficient `1-d`. All entries lie in
`[0,1]`. For the degenerate zero-leaf grid only the two boundary equations apply.
Sources: da Silva and Souza, arXiv:2209.04572v2, §2.2, equations (1) and (3). -/
theorem exact_system {ψ₁ ψ₂ : ℝ → ℝ} {m : ℕ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + mesh m * ψ₁ t ∧ 0 < 1 + mesh m * ψ₂ t) :
    let p := fixation ψ₁ ψ₂ m
    p false 0 = 0 ∧ p true m = 1 ∧ (∀ b k, p b k ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ k < m, let a := flip ψ₁ ψ₂ (mesh m) true k; let d := flip ψ₁ ψ₂ (mesh m) false (k+1)
             p true k = a * p false k + (1-a) * p true (k+1) ∧
             p false (k+1) = d * p true (k+1) + (1-d) * p false k := by
  dsimp only
  have hP := stochastic h
  obtain ⟨he,hf⟩ := ends ψ₁ ψ₂ m
  refine ⟨limUnder_pow_apply_eq_zero_of_absorbing hP he (by simp),
    limUnder_pow_apply_self_of_absorbing hP hf, fun b k =>
    ⟨limUnder_pow_apply_nonneg hP hf (b, ix m k), limUnder_pow_apply_le_one hP hf (b, ix m k)⟩, ?_⟩
  intro k hk
  have hi : (ix m k).val = k := min_eq_left hk.le
  have hj : (ix m (k+1)).val = k+1 := min_eq_left hk
  constructor
  · have row := limUnder_pow_apply_eq_sum_of_absorbing hP hf (true,ix m k)
    simp only [jumpMatrix, ↓reduceIte, hi, ite_eq_left hk, sum_mix] at row
    exact row
  · have row := limUnder_pow_apply_eq_sum_of_absorbing hP hf (false,ix m (k+1))
    simp only [jumpMatrix, Bool.false_eq_true, ↓reduceIte, hj, Nat.zero_lt_succ, ite_true,
      Nat.add_sub_cancel, sum_mix] at row
    exact row

end StarGraphFixation
