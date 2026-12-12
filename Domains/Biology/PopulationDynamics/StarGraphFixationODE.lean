/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.AbsorptionProbability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.CoupledBoundaryStability
public import Mathlib.Topology.Order.ProjIcc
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
## References

P. H. da Silva and M. O. Souza, *Continuous approximations for the fixation probability of the
Moran processes on star graphs*, Journal of Mathematical Biology 92 (2026), article 11,
<https://doi.org/10.1007/s00285-025-02309-7>, <https://arxiv.org/abs/2209.04572v2>.
-/

@[expose] public section

noncomputable section

open Finset Filter Matrix Topology

namespace StarGraphFixation

/-- With `m` leaves the grid spacing is `1/(m+1)`.
Sources: da Silva and Souza, arXiv:2209.04572v2, §2.2. -/
def mesh (m : ℕ) : ℝ := 1 / (m + 1 : ℝ)

/-- Given real mesh `z`, competing weights `z s` and `w`, take the fraction `z s/(w+z s)`.
Division by zero is totalized to zero; this is a probability for nonnegative weights of positive
sum.
Sources: da Silva and Souza, arXiv:2209.04572v2, equation (3). -/
private def flipFraction (z s w : ℝ) : ℝ := z * s / (w + z * s)

/-- On the grid `x=kz`, the relative birth and death fitnesses are `1+zψ₁` and `1+zψ₂`.
With mutant centre evaluate these at `t=(k+1)z`, otherwise at `t=kz`. Write `B,D` for these
fitnesses and `W=1-z+xzψ₁(t)`. The centre-flip coefficients are `zD/(W+zD)` for a mutant centre
and `zB/(DW+zB)` for a resident centre. These are conditional probabilities on nonabsorbing rows
with `z=1/N`, `N≥2`, and positive fitnesses. Division by zero elsewhere is totalized to zero.
Sources: da Silva and Souza, arXiv:2209.04572v2, §2.2, equations (1), (3). -/
def centerFlip (ψ₁ ψ₂ : ℝ → ℝ) (z : ℝ) (b : Bool) (k : ℕ) : ℝ :=
  let x := (k : ℝ) * z
  let t := ((if b then k + 1 else k : ℕ) : ℝ) * z
  let B := 1 + z * ψ₁ t
  let D := 1 + z * ψ₂ t
  let W := 1 - z + x * (z * ψ₁ t)
  if b then z * D / (W + z * D) else z * B / (D * W + z * B)

/-- The index of the state with `k` mutant leaves on a grid with `m` leaves is `min(k,m)`.
Sources: derived here to extend the finite grid of da Silva and Souza, arXiv:2209.04572v2, §2.2. -/
def leafIndex (m k : ℕ) : Fin (m + 1) := ⟨min k m, by omega⟩

private def atom {X : Type*} [DecidableEq X] (a t : X) : ℝ := if t = a then 1 else 0

private def mix {X : Type*} [DecidableEq X] (q : ℝ) (a b t : X) : ℝ :=
  q * atom a t + (1 - q) * atom b t

/-- For `m` leaves, the jump kernel on centre type and leaf count has two absorbing rows: resident
centre with zero mutant leaves and mutant centre with `m` mutant leaves. Else it flips the centre
with coefficient `centerFlip` and, with complementary coefficient, increases the count for a mutant
centre or decreases it for a resident centre. It is a transition matrix when `m≥1` and the
relative birth and death fitnesses are positive on the frequency grid.
Sources: da Silva and Souza, arXiv:2209.04572v2, §2.2, matrix following equation (3). -/
def jumpMatrix (ψ₁ ψ₂ : ℝ → ℝ) (m : ℕ) : Matrix (Bool × Fin (m + 1)) (Bool × Fin (m + 1)) ℝ :=
  let atom (a t : Bool × Fin (m + 1)) : ℝ := if t = a then 1 else 0
  let mix (q : ℝ) (a b t : Bool × Fin (m + 1)) := q * atom a t + (1 - q) * atom b t
  fun s t => if s.1 then
    if s.2.val < m then
      mix (centerFlip ψ₁ ψ₂ (mesh m) true s.2.val) (false, s.2) (true, leafIndex m (s.2.val + 1)) t
    else atom (true, s.2) t
  else if 0 < s.2.val then
    mix (centerFlip ψ₁ ψ₂ (mesh m) false s.2.val) (true, s.2) (false, leafIndex m (s.2.val - 1)) t
  else atom (false, s.2) t

/-- For a star with `m` leaves, from centre type `b` (`true` = mutant) and `k≤m` mutant leaves,
take the limit of the all-mutant entry of the powers of the jump matrix. For positive fitnesses
and `m≥1` this is the fixation probability. Indices `k>m` are truncated to `m`.
Sources: da Silva and Souza, arXiv:2209.04572v2, §2.2; the all-mutant state is absorbing. -/
def fixation (ψ₁ ψ₂ : ℝ → ℝ) (m : ℕ) (b : Bool) (k : ℕ) : ℝ :=
  limUnder atTop fun n : ℕ => (jumpMatrix ψ₁ ψ₂ m ^ n) (b, leafIndex m k) (true, leafIndex m m)

private theorem sum_mix {X : Type*} [Fintype X] [DecidableEq X] (q : ℝ) (a b : X) (f : X → ℝ) :
    ∑ t, mix q a b t * f t = q * f a + (1 - q) * f b := by
  simp [mix, atom, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem jump_apply (ψ₁ ψ₂ : ℝ → ℝ) (m : ℕ) (s t : Bool × Fin (m + 1)) :
    jumpMatrix ψ₁ ψ₂ m s t = if s.1 then
      if s.2.val < m then
        mix (centerFlip ψ₁ ψ₂ (mesh m) true s.2.val) (false, s.2)
          (true, leafIndex m (s.2.val + 1)) t
      else atom (true, s.2) t
    else if 0 < s.2.val then
      mix (centerFlip ψ₁ ψ₂ (mesh m) false s.2.val) (true, s.2) (false, leafIndex m (s.2.val - 1)) t
    else atom (false, s.2) t := rfl

private theorem mesh_pos (m : ℕ) : 0 < mesh m := by unfold mesh; positivity

private theorem last_mesh (m : ℕ) : (m : ℝ) * mesh m = 1 - mesh m := by
  unfold mesh
  field_simp
  ring

/-- **Conditioning a death-birth update on a change of state.**
Take `k<m` on a star with `m` leaves, `z=1/(m+1)`, and positive relative birth and death
fitnesses `B=1+zψ₁((k+1)z)`, `D=1+zψ₂((k+1)z)`. Both states on this edge have `j=k+1` mutants,
so the total death weight is `T=jD+m-k`. With a mutant centre the two change probabilities are
`(D/T)(m-k)/S` and `(m-k)/T`, where `S=m-k+kB` is the leaves' total birth weight. With a resident
centre they are `(1/T)jB/R` and `jD/T`, where `R=m-j+jB`. In each case dividing the centre-flip
probability by the sum of the two change probabilities gives the grid coefficient `centerFlip`.
Sources: da Silva and Souza, arXiv:2209.04572v2, §2.2, death-birth update rule and equation (3).
-/
theorem centerFlip_eq_conditional {ψ₁ ψ₂ : ℝ → ℝ} {m k : ℕ} (hk : k < m)
    (hB : 0 < 1 + mesh m * ψ₁ (((k + 1 : ℕ) : ℝ) * mesh m))
    (hD : 0 < 1 + mesh m * ψ₂ (((k + 1 : ℕ) : ℝ) * mesh m)) :
    let z := mesh m; let j := ((k + 1 : ℕ) : ℝ); let B := 1 + z * ψ₁ (j * z)
    let D := 1 + z * ψ₂ (j * z); let r := (m : ℝ) - k; let T := j * D + r
    let S := r + k * B; let R := (m - j) + j * B
    let c := D / T * (r / S); let d := 1 / T * (j * B / R)
    centerFlip ψ₁ ψ₂ z true k = c / (c + r / T) ∧
      centerFlip ψ₁ ψ₂ z false (k + 1) = d / (d + j * D / T) := by
  let z := mesh m
  let j := ((k + 1 : ℕ) : ℝ)
  let B := 1 + z * ψ₁ (j * z)
  let D := 1 + z * ψ₂ (j * z)
  let r := (m : ℝ) - k
  let T := j * D + r
  let S := r + k * B
  let R := ((m : ℝ) - j) + j * B
  have hz : 0 < z := mesh_pos m
  have hr : 0 < r := sub_pos.mpr (by exact_mod_cast hk)
  have hj : 0 < j := by dsimp [j]; positivity
  have hjm : 0 ≤ (m : ℝ) - j := sub_nonneg.mpr (show ((k + 1 : ℕ) : ℝ) ≤ m by
    exact_mod_cast (show k + 1 ≤ m from hk))
  have hpB : 0 < B := hB
  have hpD : 0 < D := hD
  have hT : 0 < T := by dsimp only [T]; positivity
  have hS : 0 < S := by dsimp only [S]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hc : 1 - z + (k : ℝ) * z * (z * ψ₁ (j * z)) = z * S := by
    dsimp only [S, r, B]; linear_combination -(last_mesh m)
  have hd : 1 - z + j * z * (z * ψ₁ (j * z)) = z * R := by
    dsimp only [R, B]; linear_combination -(last_mesh m)
  change z * D / ((1 - z + k * z * (z * ψ₁ (j * z))) + z * D) =
      (D / T * (r / S)) / (D / T * (r / S) + r / T) ∧
    z * B / (D * (1 - z + j * z * (z * ψ₁ (j * z))) + z * B) =
      (1 / T * (j * B / R)) / (1 / T * (j * B / R) + j * D / T)
  rw [hc, hd]
  constructor <;> field_simp <;> ring

private theorem frac_mem {z s w : ℝ} (hz : 0 < z) (hs : 0 < s) (hw : 0 ≤ w) :
    flipFraction z s w ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : 0 < w + z * s := by positivity
  exact ⟨div_nonneg (mul_nonneg hz.le hs.le) hd.le, (div_le_one hd).mpr (by linarith)⟩

private theorem flip_mem {ψ₁ ψ₂ : ℝ → ℝ} {m k : ℕ} (hk : k ≤ m)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + mesh m * ψ₁ t ∧ 0 < 1 + mesh m * ψ₂ t)
    (b : Bool) : centerFlip ψ₁ ψ₂ (mesh m) b k ∈ Set.Icc (0 : ℝ) 1 := by
  let z := mesh m
  let x := (k : ℝ) * z
  let t := ((if b then k + 1 else k : ℕ) : ℝ) * z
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
        dsimp [x, z] at hxr; linarith only [hxr]
  obtain ⟨hB, hD⟩ := h t ht
  have hw : 0 ≤ 1 - z + x * (z * ψ₁ t) := by
    nlinarith [mul_nonneg hx hB.le]
  cases b
  · exact frac_mem hz hB (mul_nonneg hD.le hw)
  · exact frac_mem hz hD hw

private theorem stochastic {ψ₁ ψ₂ : ℝ → ℝ} {m : ℕ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + mesh m * ψ₁ t ∧ 0 < 1 + mesh m * ψ₂ t) :
    jumpMatrix ψ₁ ψ₂ m ∈ rowStochastic ℝ _ := by
  rw [mem_rowStochastic_iff_sum]
  have hn (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (a b t : Bool × Fin (m + 1)) :
      0 ≤ mix q a b t := by
    obtain ⟨hq₀, hq₁⟩ := hq
    simp only [mix, atom]; split_ifs <;> nlinarith
  constructor
  · rintro ⟨b, i⟩ t
    have hq := flip_mem (Nat.le_of_lt_succ i.isLt) h b
    cases b <;> simp only [jump_apply, Bool.false_eq_true, ↓reduceIte] at * <;> split
    all_goals first | exact hn _ hq _ _ _ | simp [atom]; split_ifs <;> norm_num
  · rintro ⟨b, i⟩
    have hs (q : ℝ) (a c : Bool × Fin (m + 1)) : ∑ t, mix q a c t = 1 := by
      simpa using sum_mix q a c (fun _ => 1)
    cases b <;> simp only [jump_apply, Bool.false_eq_true, ↓reduceIte] <;> split
    all_goals first | exact hs .. | simp [atom]

private theorem ends (ψ₁ ψ₂ : ℝ → ℝ) (m : ℕ) :
    jumpMatrix ψ₁ ψ₂ m (false, leafIndex m 0) (false, leafIndex m 0) = 1 ∧
    jumpMatrix ψ₁ ψ₂ m (true, leafIndex m m) (true, leafIndex m m) = 1 := by
  simp [jump_apply, leafIndex, atom]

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
    ∀ k < m, let a := centerFlip ψ₁ ψ₂ (mesh m) true k
             let d := centerFlip ψ₁ ψ₂ (mesh m) false (k + 1)
             p true k = a * p false k + (1 - a) * p true (k + 1) ∧
             p false (k + 1) = d * p true (k + 1) + (1 - d) * p false k := by
  dsimp only
  have hP := stochastic h
  obtain ⟨he, hf⟩ := ends ψ₁ ψ₂ m
  refine ⟨limUnder_pow_apply_eq_zero_of_absorbing hP he (by simp),
    limUnder_pow_apply_self_of_absorbing hP hf, fun b k =>
    ⟨limUnder_pow_apply_nonneg hP hf (b, leafIndex m k),
      limUnder_pow_apply_le_one hP hf (b, leafIndex m k)⟩, ?_⟩
  intro k hk
  have hi : (leafIndex m k).val = k := min_eq_left hk.le
  have hj : (leafIndex m (k + 1)).val = k + 1 := min_eq_left hk
  constructor
  · have row := limUnder_pow_apply_eq_sum_of_absorbing hP hf (true, leafIndex m k)
    simp only [jump_apply, ↓reduceIte, hi, ite_eq_left hk, sum_mix] at row
    exact row
  · have row := limUnder_pow_apply_eq_sum_of_absorbing hP hf (false, leafIndex m (k + 1))
    simp only [jump_apply, Bool.false_eq_true, ↓reduceIte, hj, Nat.zero_lt_succ,
      Nat.add_sub_cancel, sum_mix] at row
    exact row

/-! ## The differential boundary-value problem -/

local notation "extendProfile" => fun p : ℝ → ℝ =>
  Set.IccExtend (show (0 : ℝ) ≤ 1 by norm_num) (fun y => p y)

private theorem continuous_extend {p : ℝ → ℝ} (h : ContinuousOn p (Set.Icc 0 1)) :
    Continuous (extendProfile p) :=
  continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp h)

private def primitive (w : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, w y

/-- For endpoint-extended selection profiles, the two corrector integrands are
`1+ψ₁(x)-(1+2x)ψ₂(x)` (`true`) and `1+(1-2x)ψ₂(x)` (`false`).
Sources: da Silva and Souza, arXiv:2209.04572v2, §3.1, quadratures following equation (7). -/
def integrand (ψ₁ ψ₂ : ℝ → ℝ) (b : Bool) (x : ℝ) : ℝ :=
  if b then 1 + extendProfile ψ₁ x - (1 + 2 * x) * extendProfile ψ₂ x
  else 1 + (1 - 2 * x) * extendProfile ψ₂ x

private theorem contIntegrand {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : ContinuousOn ψ₁ (Set.Icc 0 1))
    (h₂ : ContinuousOn ψ₂ (Set.Icc 0 1)) (b : Bool) : Continuous (integrand ψ₁ ψ₂ b) := by
  have h₁' := continuous_extend h₁
  have h₂' := continuous_extend h₂
  cases b <;> unfold integrand <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- The leading profile at mesh `z` is `(1+x)/(2-z)` for a mutant centre and `x/(2-z)` for a
resident centre. It is defined for all real `x,z`, with division by zero totalized to zero.
Sources: da Silva and Souza, arXiv:2209.04572v2, §3.1, equation (6). -/
def leading (z : ℝ) (b : Bool) (x : ℝ) : ℝ := (if b then 1 + x else x) / (2 - z)

/-- Put `L=1-z`, `D=2-z`. Write `I(x)` and `J(x)` for the integrals from `0` to `x` of
`1+ψ₁(y)-(1+2y)ψ₂(y)` and `1+(1-2y)ψ₂(y)`, respectively, extending fitness profiles by their
endpoint values outside `[0,1]`. Set `V(x)=L I(L)/D-J(L)+J(x)`. The mutant-centre corrector is
`((1+x)V(x)-x I(x))/D`; the resident-centre corrector is `(xV(x)+(1-x)I(x))/D`.
These formulas use totalized real division; for the star `z=1/N`.
Sources: da Silva and Souza, arXiv:2209.04572v2, §3.1, quadratures after equation (7). -/
def corrector (ψ₁ ψ₂ : ℝ → ℝ) (z : ℝ) (b : Bool) (x : ℝ) : ℝ :=
  let I (y : ℝ) := ∫ k in (0 : ℝ)..y, integrand ψ₁ ψ₂ true k
  let J (y : ℝ) := ∫ k in (0 : ℝ)..y, integrand ψ₁ ψ₂ false k
  let V := (1 - z) * I (1 - z) / (2 - z) - J (1 - z) + J x
  (if b then (1 + x) * V - x * I x else x * V + (1 - x) * I x) / (2 - z)

/-- **The two backward differential systems on the star.**
Assume `0≤z≤1` and the two selection profiles are continuous on `[0,1]` (in particular this
includes smooth profiles). Then `f₁,f₂=leading` satisfy `f₁'=f₁-f₂=f₂'`, `f₁(1-z)=1`, `f₂(0)=0`.
The quadratures `g₁,g₂=corrector` satisfy `g₂+g₁'-g₁=(1-xψ₁(x)+ψ₂(x))/(2-z)` and
`g₁-g₂'-g₂=((x-1)ψ₁(x)+ψ₂(x)-1)/(2-z)`, with `g₁(1-z)=g₂(0)=0`. The derivative statements
hold for each `x∈[0,1]`, including the endpoints using the continuous extension of the integrands.
Sources: da Silva and Souza, arXiv:2209.04572v2, §3.1, equations (5)–(7). -/
theorem backward_ode {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : ContinuousOn ψ₁ (Set.Icc 0 1))
    (h₂ : ContinuousOn ψ₂ (Set.Icc 0 1)) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let f := leading z; let g := corrector ψ₁ ψ₂ z
    f true (1 - z) = 1 ∧ f false 0 = 0 ∧ g true (1 - z) = 0 ∧ g false 0 = 0 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (f true) (f true x - f false x) x ∧
      HasDerivAt (f false) (f true x - f false x) x ∧
      HasDerivAt (g true) (g true x - g false x + (1 - x * ψ₁ x + ψ₂ x) / (2 - z)) x ∧
      HasDerivAt (g false) (g true x - g false x - ((x - 1) * ψ₁ x + ψ₂ x - 1) / (2 - z)) x := by
  dsimp only
  have hn : 2 - z ≠ 0 := by linarith [hz.2]
  let I := primitive (integrand ψ₁ ψ₂ true)
  let J := primitive (integrand ψ₁ ψ₂ false)
  let c := (1 - z) * I (1 - z) / (2 - z) - J (1 - z)
  let V x := c + J x
  have g₁ (y : ℝ) : corrector ψ₁ ψ₂ z true y = ((1 + y) * V y - y * I y) / (2 - z) := rfl
  have g₂ (y : ℝ) : corrector ψ₁ ψ₂ z false y = (y * V y + (1 - y) * I y) / (2 - z) := rfl
  refine ⟨?_, by simp [leading], ?_, by simp [corrector], ?_⟩
  · simp only [leading, ↓reduceIte]; field_simp; ring
  · change ((1 + (1 - z)) * (c + J (1 - z)) - (1 - z) * I (1 - z)) / (2 - z) = 0
    dsimp [c]; field_simp; ring
  intro x hx
  have hI : HasDerivAt I (integrand ψ₁ ψ₂ true x) x :=
    ((contIntegrand h₁ h₂ true).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hJ : HasDerivAt J (integrand ψ₁ ψ₂ false x) x :=
    ((contIntegrand h₁ h₂ false).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hV : HasDerivAt V (integrand ψ₁ ψ₂ false x) x := hJ.const_add c
  have hplus := (hasDerivAt_id x).const_add (1 : ℝ)
  have hminus := (hasDerivAt_id x).const_sub (1 : ℝ)
  refine ⟨(hplus.div_const _).congr_deriv ?_, ((hasDerivAt_id x).div_const _).congr_deriv ?_,
    ((((hplus.mul hV).sub ((hasDerivAt_id x).mul hI)).div_const _)).congr_deriv ?_,
    (((((hasDerivAt_id x).mul hV).add (hminus.mul hI)).div_const _)).congr_deriv ?_⟩
  all_goals simp only [leading, g₁, g₂, integrand, Set.IccExtend_of_mem _ _ hx,
    Bool.false_eq_true, ↓reduceIte, id_eq]; ring

/-! ## Uniform estimates -/

private theorem frac_err {z s w K : ℝ} (hz : 0 < z) (hs : 0 ≤ s) (hw : 1 / 4 ≤ w)
    (hK : 0 ≤ K) (he : |s - w| ≤ K * z) : |(1 + z) * flipFraction z s w - z| ≤ 4 * K * z ^ 2 := by
  have hd : 0 < w + z * s := by nlinarith [mul_nonneg hz.le hs]
  have hid : (1 + z) * flipFraction z s w - z = z * (s - w) / (w + z * s) := by
    unfold flipFraction; field_simp; ring
  rw [hid, abs_div, abs_mul, abs_of_pos hz, abs_of_pos hd, div_le_iff₀ hd]
  have hl : 1 / 4 ≤ w + z * s := by nlinarith [mul_nonneg hz.le hs]
  nlinarith [mul_le_mul_of_nonneg_left he hz.le,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ 4 * K * z ^ 2 by positivity)]

private theorem flip_error {z x a d B : ℝ} (hz : 0 < z) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hB : 1 ≤ B) (hzB : (B + 1) * z ≤ 1 / 4) (ha : |a| ≤ B) (hd : |d| ≤ B) :
    let W := 1 - z + x * (z * a); let D := 1 + z * d; let A := 1 + z * a
    |(1 + z) * flipFraction z D W - z| ≤ 16 * (B + 1) * z ^ 2 ∧
      |(1 + z) * flipFraction z A (D * W) - z| ≤ 16 * (B + 1) * z ^ 2 := by
  let W := 1 - z + x * (z * a)
  let D := 1 + z * d
  let A := 1 + z * a
  have eA : |A - 1| ≤ B * z := by
    simpa [A, abs_mul, abs_of_pos hz, mul_comm] using (mul_le_mul_of_nonneg_right ha hz.le)
  have eD : |D - 1| ≤ B * z := by
    simpa [D, abs_mul, abs_of_pos hz, mul_comm] using (mul_le_mul_of_nonneg_right hd hz.le)
  have eW : |W - 1| ≤ (B + 1) * z := by
    have he : W - 1 = -z + x * (z * a) := by dsimp [W]; ring
    have h := abs_add_le (-z) (x * (z * a))
    rw [abs_neg, abs_of_pos hz, abs_mul, abs_of_nonneg hx.1, abs_mul, abs_of_pos hz] at h
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left ha hz.le,
      mul_le_mul_of_nonneg_right hx.2 (mul_nonneg hz.le (abs_nonneg a))]
  have Dw : 1 / 4 ≤ D * W := by
    have h₁ := (abs_le.mp eD).1; have h₂ := (abs_le.mp eW).1
    nlinarith [mul_nonneg (show 0 ≤ D - 3 / 4 by linarith) (show 0 ≤ W - 3 / 4 by linarith)]
  have Dpos : 0 ≤ D := by linarith [(abs_le.mp eD).1]
  have Dle : D ≤ 2 := by linarith [(abs_le.mp eD).2]
  have ew' : |D * W - 1| ≤ (3 * (B + 1)) * z := by
    have h := abs_add_le (D * (W - 1)) (D - 1)
    rw [abs_mul, abs_of_nonneg Dpos] at h
    rw [show D * W - 1 = D * (W - 1) + (D - 1) by ring]
    nlinarith [mul_le_mul_of_nonneg_right Dle (abs_nonneg (W - 1))]
  have diff {a b : ℝ} (ha' : |a - 1| ≤ B * z) (hb' : |b - 1| ≤ 3 * (B + 1) * z) :
      |a - b| ≤ (4 * (B + 1)) * z := by
    have h := abs_sub_le a 1 b
    rw [abs_sub_comm 1 b] at h
    linarith
  have hW : 1 / 4 ≤ W := by linarith [(abs_le.mp eW).1]
  constructor
  · convert frac_err hz Dpos hW (show 0 ≤ 4 * (B + 1) by linarith)
      (diff eD (by nlinarith [mul_nonneg (show 0 ≤ B + 1 by linarith) hz.le] :
        |W - 1| ≤ 3 * (B + 1) * z)) using 1
    ring
  · convert frac_err hz (show 0 ≤ A by linarith [(abs_le.mp eA).1]) Dw
      (show 0 ≤ 4 * (B + 1) by linarith) (diff eA ew') using 1
    ring

private theorem corrector_bound {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : ContinuousOn ψ₁ (Set.Icc 0 1))
    (h₂ : ContinuousOn ψ₂ (Set.Icc 0 1)) : ∃ G : ℝ, 0 ≤ G ∧ ∀ z ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ b, |corrector ψ₁ ψ₂ z b x| ≤ G := by
  let S := (Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1)
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hp (b : Bool) : Continuous (primitive (integrand ψ₁ ψ₂ b)) :=
    (intervalIntegral.differentiable_integral_of_continuous (contIntegrand h₁ h₂ b)).continuous
  have hden (p : ℝ × ℝ) (h : p ∈ S) : 2 - p.1 ≠ 0 := by linarith [h.1.2]
  have hcont (b : Bool) : ContinuousOn (fun p : ℝ × ℝ => |corrector ψ₁ ψ₂ p.1 b p.2|) S := by
    let I := primitive (integrand ψ₁ ψ₂ true)
    let J := primitive (integrand ψ₁ ψ₂ false)
    have hI : Continuous I := hp true
    have hJ : Continuous J := hp false
    let V (p : ℝ × ℝ) := (1 - p.1) * I (1 - p.1) / (2 - p.1) - J (1 - p.1) + J p.2
    have hV : ContinuousOn V S := by dsimp only [V]; fun_prop (disch := exact hden)
    cases b
    · change ContinuousOn (fun p => |(p.2 * V p + (1 - p.2) * I p.2) / (2 - p.1)|) S
      fun_prop (disch := exact hden)
    · change ContinuousOn (fun p => |((1 + p.2) * V p - p.2 * I p.2) / (2 - p.1)|) S
      fun_prop (disch := exact hden)
  obtain ⟨T, hT⟩ := hc.bddAbove_image (hcont true)
  obtain ⟨F, hF⟩ := hc.bddAbove_image (hcont false)
  refine ⟨max 0 (max T F), le_max_left .., ?_⟩
  intro z hz x hx b
  cases b
  · exact (hF ⟨(z, x), ⟨hz, hx⟩, rfl⟩).trans ((le_max_right T F).trans (le_max_right ..))
  · exact (hT ⟨(z, x), ⟨hz, hx⟩, rfl⟩).trans ((le_max_left T F).trans (le_max_right ..))

/-- **Uniform death-birth fixation approximation on a star.**
Fix two real selection profiles continuous on `[0,1]` (thus also for the source's smooth
profiles). There is one positive constant `C` such that for every sufficiently large population
`N=m+1`, every mutant leaf count `k≤m`, and either centre type, the exact fixation probability
differs from `f(k/N)+g(k/N)/N` by at most `C/N`. Fitnesses are `1+ψᵢ/N`, hence positive for all
sufficiently large `N`. The bound is simultaneous in state and centre type, i.e. in sup norm.
Sources: da Silva and Souza, arXiv:2209.04572v2, §3.1, Theorem 1; the discrete stability proof
here also covers continuous profiles. -/
private theorem eventual_approximation {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : ContinuousOn ψ₁ (Set.Icc 0 1))
    (h₂ : ContinuousOn ψ₂ (Set.Icc 0 1)) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ k ≤ m, ∀ b, let z := mesh m; let x := (k : ℝ) * z
        |fixation ψ₁ ψ₂ m b k - (leading z b x + z * corrector ψ₁ ψ₂ z b x)| ≤ C * z := by
  obtain ⟨T, hT⟩ := isCompact_Icc.bddAbove_image (h₁.abs.add h₂.abs)
  let B := max 1 T
  have hB : 1 ≤ B := le_max_left ..
  have hψ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : |ψ₁ t| ≤ B ∧ |ψ₂ t| ≤ B := by
    have h : |ψ₁ t| + |ψ₂ t| ≤ B := (hT ⟨t, ht, rfl⟩).trans (le_max_right ..)
    constructor <;> linarith [abs_nonneg (ψ₁ t), abs_nonneg (ψ₂ t)]
  obtain ⟨G, hG, hg⟩ := corrector_bound h₁ h₂
  refine ⟨96 * (B + 1) + G, by linarith, ?_⟩
  have lim : Tendsto (fun m : ℕ => (B + 1) * mesh m) atTop (𝓝 ((B + 1) * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
  filter_upwards [lim.eventually_lt_const (show (B + 1) * 0 < 1 / 4 by norm_num)] with m hzB
  let z := mesh m
  have hz : 0 < z := mesh_pos m
  have hmz : (m : ℝ) * z = 1 - z := last_mesh m
  have hz1 : z ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hz.le]
  have grid {k : ℕ} (hk : k ≤ m) : (k : ℝ) * z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hz.le,
      (mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hk) hz.le).trans
        (by linarith only [hmz, hz])⟩
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 < 1 + z * ψ₁ t ∧ 0 < 1 + z * ψ₂ t := by
    have H {a : ℝ} (ha : |a| ≤ B) : 0 < 1 + z * a := by
      have hzB' : (B + 1) * z ≤ 1 / 4 := hzB.le
      nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hz.le]
    exact ⟨H (hψ t ht).1, H (hψ t ht).2⟩
  obtain ⟨hv, hu, hrange, hstep⟩ := exact_system (m := m) hpos
  let p := fixation ψ₁ ψ₂ m
  let E := 16 * (B + 1) * z ^ 2
  have he (i : ℕ) (hi : i < m) :
      |p true (i + 1) - p true i - z * (p true i - p false i)| ≤ E ∧
      |p false (i + 1) - p false i - z * (p true (i + 1) - p false (i + 1))| ≤ E := by
    let a := centerFlip ψ₁ ψ₂ z true i
    let d := centerFlip ψ₁ ψ₂ z false (i + 1)
    obtain ⟨hC, hR⟩ := hstep i hi
    change p true i = a * p false i + (1 - a) * p true (i + 1) at hC
    change p false (i + 1) = d * p true (i + 1) + (1 - d) * p false i at hR
    have t := grid (k := i + 1) hi
    obtain ⟨ha, hd⟩ := hψ _ t
    have hA : |(1 + z) * a - z| ≤ E := (flip_error hz (grid hi.le) hB hzB.le ha hd).1
    have hD : |(1 + z) * d - z| ≤ E := (flip_error hz t hB hzB.le ha hd).2
    have hgap : |p true (i + 1) - p false i| ≤ 1 := abs_le.mpr (by
      have H := hrange true (i + 1); have H' := hrange false i
      exact ⟨by linarith [H.1, H'.2], by linarith [H.2, H'.1]⟩)
    have H {w : ℝ} (hw : |w| ≤ E) : |w * (p true (i + 1) - p false i)| ≤ E := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hgap (abs_nonneg w)).trans (by simpa using hw)
    constructor
    · convert H hA using 1
      congr 1
      rw [hC]; ring
    · convert H hD using 1
      congr 1
      rw [hR]; ring
  intro k hk b
  have h := FiniteDifference.coupled_boundary_stability (u := p true) (v := p false)
    hz.le (show 0 ≤ E by dsimp [E]; positivity) (by linarith only [hmz, hz]) hv hu
    (fun i hi => (he i hi).1) (fun i hi => (he i hi).2) hk
  have hlead : |p b k - leading z b (k * z)| ≤ 6 * m * E := by
    have hn : 1 + m * z = 2 - z := by linarith
    cases b <;> simp only [leading, Bool.false_eq_true, ↓reduceIte, hn] at *
    · exact h.2
    · exact h.1
  have hscale : 6 * (m : ℝ) * E ≤ 96 * (B + 1) * z := by
    dsimp [E]
    have H := mul_le_mul_of_nonneg_right (show (m : ℝ) * z ≤ 1 by linarith)
      (show 0 ≤ (B + 1) * z by positivity)
    nlinarith only [H]
  have ht := abs_sub_le (p b k) (leading z b (k * z))
    (leading z b (k * z) + z * corrector ψ₁ ψ₂ z b (k * z))
  rw [show leading z b (k * z) - (leading z b (k * z) + z * corrector ψ₁ ψ₂ z b (k * z)) =
    -(z * corrector ψ₁ ψ₂ z b (k * z)) by ring, abs_neg, abs_mul, abs_of_pos hz] at ht
  nlinarith [mul_le_mul_of_nonneg_left (hg z ⟨hz.le, hz1⟩ _ (grid hk) b) hz.le]

/-- **Uniform ODE approximation for the death-birth fixation vector on a star.**
Fix real birth and death selection profiles continuous on `[0,1]` (in particular, smooth profiles
as in the source). There is a single `C>0` for every star size `N=m+1` for which both relative
fitnesses `1+ψᵢ(t)/N` are positive on `[0,1]`. For every `k≤m`, in either centre state, the
absolute error between the exact fixation probability and `f(k/N)+g(k/N)/N` is at most `C/N`.
Thus the estimate holds in the sup norm over all `2N` states. Here `f` and `g` are the explicit
boundary-value solutions in `backward_ode`.
Sources: da Silva and Souza, arXiv:2209.04572v2, §3.1, Theorem 1 and Appendix A; proved here by
a coupled finite-difference estimate which only requires continuity of the selection profiles. -/
theorem uniform_approximation {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : ContinuousOn ψ₁ (Set.Icc 0 1))
    (h₂ : ContinuousOn ψ₂ (Set.Icc 0 1)) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + mesh m * ψ₁ t ∧ 0 < 1 + mesh m * ψ₂ t) →
      ∀ k ≤ m, ∀ b, let z := mesh m; let x := (k : ℝ) * z
        |fixation ψ₁ ψ₂ m b k - (leading z b x + z * corrector ψ₁ ψ₂ z b x)| ≤ C * z := by
  obtain ⟨C, hC, h⟩ := eventual_approximation h₁ h₂
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  obtain ⟨G, hG, hg⟩ := corrector_bound h₁ h₂
  refine ⟨max C ((M + 1 : ℝ) * (3 + G)), hC.trans_le (le_max_left ..), ?_⟩
  intro m hpos k hk b
  dsimp only
  have hz := mesh_pos m
  by_cases hm : M ≤ m
  · exact (hM m hm k hk b).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hz.le)
  have hlast := last_mesh m
  have hz₁ : mesh m ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hz.le]
  let x := (k : ℝ) * mesh m
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hz.le, ?_⟩
    exact (mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ m by exact_mod_cast hk) hz.le).trans
      (by linarith only [hlast, hz])
  have he : |fixation ψ₁ ψ₂ m b k| ≤ 1 := by
    obtain ⟨h₀, h₁'⟩ := (exact_system hpos).2.2.1 b k
    rwa [abs_of_nonneg h₀]
  have hf : |leading (mesh m) b x| ≤ 2 := by
    have hd : 0 < 2 - mesh m := by linarith
    cases b <;> simp only [leading, Bool.false_eq_true, ↓reduceIte, abs_div, abs_of_pos hd]
    · rw [abs_of_nonneg hx.1, div_le_iff₀ hd]; linarith [hx.2]
    · rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ 1 + x), div_le_iff₀ hd]; linarith [hx.2]
  have hc : |mesh m * corrector ψ₁ ψ₂ (mesh m) b x| ≤ G := by
    rw [abs_mul, abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left (hg _ ⟨hz.le, hz₁⟩ x hx b) hz.le).trans
      ((mul_le_mul_of_nonneg_right hz₁ hG).trans_eq (one_mul G))
  have hn : 1 ≤ (M + 1 : ℝ) * mesh m := by
    unfold mesh; rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity), one_mul]
    have hmn : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hm))
    linarith
  have hb : 3 + G ≤ ((M + 1 : ℝ) * (3 + G)) * mesh m := by
    nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ 3 + G by linarith)]
  refine le_trans (b := 3 + G) ?_
    (hb.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hz.le))
  have ht := abs_sub_le (fixation ψ₁ ψ₂ m b k) 0
    (leading (mesh m) b x + mesh m * corrector ψ₁ ψ₂ (mesh m) b x)
  rw [sub_zero, zero_sub, abs_neg] at ht
  change |fixation ψ₁ ψ₂ m b k - (leading (mesh m) b x + _)| ≤ _
  linarith [abs_add_le (leading (mesh m) b x) (mesh m * corrector ψ₁ ψ₂ (mesh m) b x)]

/-- **Single-mutant placements for the death-birth star.**
Fix continuous real birth and death selection profiles on `[0,1]`. With `N=m+1` vertices,
there exists a constant `C>0` such that for every sufficiently large `N` the fixation probability
starting with only the centre mutant is within `C/N` of `1/2`, and the fixation probability
starting with only one mutant leaf is at most `C/N` in absolute value.
Sources: da Silva and Souza, arXiv:2209.04572v2, §3.1, Theorem 1, and §5.2. -/
theorem single_mutant_bounds {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : ContinuousOn ψ₁ (Set.Icc 0 1))
    (h₂ : ContinuousOn ψ₂ (Set.Icc 0 1)) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      |fixation ψ₁ ψ₂ m true 0 - 1 / 2| ≤ C * mesh m ∧
      |fixation ψ₁ ψ₂ m false 1| ≤ C * mesh m := by
  obtain ⟨C, hC, h⟩ := eventual_approximation h₁ h₂
  obtain ⟨G, hG, hg⟩ := corrector_bound h₁ h₂
  refine ⟨C + G + 1, by linarith, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with m hm hm₁
  let z := mesh m
  have hz : 0 < z := mesh_pos m
  have hz₁ : z ≤ 1 := by
    have hlast := last_mesh m
    change (m : ℝ) * z = 1 - z at hlast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hz.le]
  have hh := hm 0 (Nat.zero_le _) true
  have hl := hm 1 hm₁ false
  simp only [Nat.cast_zero, zero_mul, leading, ↓reduceIte, add_zero] at hh
  simp only [Nat.cast_one, one_mul, leading, Bool.false_eq_true, ↓reduceIte] at hl
  have eg (b : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      |z * corrector ψ₁ ψ₂ z b x| ≤ z * G := by
    rw [abs_mul, abs_of_pos hz]
    exact mul_le_mul_of_nonneg_left (hg z ⟨hz.le, hz₁⟩ x hx b) hz.le
  have ed : 0 < 2 - z := by linarith
  have h₀ : |1 / (2 - z) - 1 / 2| ≤ z := by
    rw [show 1 / (2 - z) - 1 / 2 = z / (2 * (2 - z)) by field_simp; ring,
      abs_of_nonneg (div_nonneg hz.le (by positivity)), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hz₁ hz.le]
  have h₁' : |z / (2 - z)| ≤ z := by
    rw [abs_of_nonneg (div_nonneg hz.le ed.le), div_le_iff₀ ed]
    nlinarith [mul_le_mul_of_nonneg_left hz₁ hz.le]
  have combine {p f g l : ℝ} (hp : |p - (f + g)| ≤ C * z) (hf : |f - l| ≤ z) (hg : |g| ≤ z * G) :
      |p - l| ≤ (C + G + 1) * z := by
    have he : p - l = (p - (f + g)) + ((f - l) + g) := by ring
    rw [he]
    nlinarith [abs_add_le (p - (f + g)) ((f - l) + g), abs_add_le (f - l) g]
  exact ⟨combine hh h₀ (eg true (by constructor <;> norm_num)),
    by simpa using combine (l := 0) hl (by simpa using h₁') (eg false ⟨hz.le, hz₁⟩)⟩

end StarGraphFixation
