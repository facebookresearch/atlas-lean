/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Periodic orbit of a periodically forced linear difference equation

Transition matrices `transMat` and the monodromy matrix `monodromy` of the forced
linear recurrence `x (t + 1) = Υ t *ᵥ x t + Λ t`, its solutions `IsSolution`, and the
proof that for a period `p ≥ 1` and nonnegative `p`-periodic data whose complexified
monodromy matrix has spectral radius below one, there is a unique `p`-periodic
solution, every solution converges to it geometrically, and the periodic orbit is
nonnegative.

Source: N. Chitnis, D. Hardy and T. Smith, "A periodically-forced mathematical model
for the seasonal dynamics of malaria in mosquitoes", Bulletin of Mathematical Biology
(2012), Section 2, Theorem 2.1 (proved via Cushing's theorem on periodic difference
equations), https://doi.org/10.1007/s11538-011-9710-0.
-/

@[expose] public section

namespace WantedExt.Biology.ForcedLinearRecurrencePeriodicOrbitWanted

open scoped Matrix BigOperators ENNReal Topology
open scoped Matrix.Norms.Operator

/-- Transition matrix `Φ (t, s) = Υ (t - 1) ⋯ Υ (s)` of the recurrence
`x (t + 1) = Υ t *ᵥ x t + Λ t`, with `Φ (s, s) = 1`. For `t < s` the product is
empty and the value is totalized to `1`. -/
def transMat (η : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ) (t s : ℕ) :
    Matrix (Fin η) (Fin η) ℝ :=
  Nat.rec (motive := fun _ => Matrix (Fin η) (Fin η) ℝ) 1
    (fun k acc => Υ (s + k) * acc) (t - s)

/-- Monodromy matrix `Φ = Φ (p, 0)` over one period. -/
def monodromy (η : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ) (p : ℕ) :
    Matrix (Fin η) (Fin η) ℝ :=
  transMat η Υ p 0

/-- Solutions of the forced linear recurrence `x (t + 1) = Υ t *ᵥ x t + Λ t`. -/
def IsSolution (η : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ) (Λ : ℕ → (Fin η → ℝ))
    (x : ℕ → (Fin η → ℝ)) : Prop :=
  ∀ (t : ℕ), x (t + 1) = Υ t *ᵥ x t + Λ t

/-- The transition matrix over an empty interval is the identity. -/
private theorem transMat_self (η : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ) (s : ℕ) :
    transMat η Υ s s = 1 := by
  simp [transMat]

/-- One-step recursion for the transition matrix. -/
private theorem transMat_succ (η : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ) (t s : ℕ)
    (h : s ≤ t) : transMat η Υ (t + 1) s = Υ t * transMat η Υ t s := by
  unfold transMat
  have hsub : t + 1 - s = (t - s) + 1 := by omega
  rw [hsub, Nat.rec_add_one]
  congr 1
  congr 1
  omega

/-- Composition of transition matrices over adjacent intervals. -/
private theorem transMat_comp (η : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ) (t u s : ℕ)
    (hsu : s ≤ u) (hut : u ≤ t) :
    transMat η Υ t u * transMat η Υ u s = transMat η Υ t s := by
  induction t, hut using Nat.le_induction with
  | base => rw [transMat_self, one_mul]
  | succ n hmn IH =>
    rw [transMat_succ η Υ n u hmn, mul_assoc, IH]
    exact (transMat_succ η Υ n s (le_trans hsu hmn)).symm

/-- Transition matrices of a nonnegative sequence are nonnegative. -/
private theorem transMat_nonneg (η : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ)
    (hΥ_nonneg : ∀ (t : ℕ) (i j : Fin η), 0 ≤ Υ t i j) (t s : ℕ) :
    ∀ (i j : Fin η), 0 ≤ transMat η Υ t s i j := by
  have key : ∀ (n ss : ℕ) (i j : Fin η), 0 ≤
      (Nat.rec (motive := fun _ => Matrix (Fin η) (Fin η) ℝ) 1
        (fun k acc => Υ (ss + k) * acc) n) i j := by
    intro n ss
    induction n with
    | zero =>
      intro i j
      change 0 ≤ (1 : Matrix (Fin η) (Fin η) ℝ) i j
      rw [Matrix.one_apply]
      split_ifs <;> positivity
    | succ n IH =>
      intro i j
      rw [Nat.rec_add_one]
      simp only [Matrix.mul_apply]
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (hΥ_nonneg _ _ _) (IH k j))
  exact fun i j => key (t - s) s i j

/-- The transition matrix is invariant under joint shifts by multiples of the period. -/
private theorem transMat_shift (η p : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ)
    (hΥ : ∀ t : ℕ, Υ (t + p) = Υ t) (t s q : ℕ) :
    transMat η Υ (t + q * p) (s + q * p) = transMat η Υ t s := by
  unfold transMat
  have hsub : t + q * p - (s + q * p) = t - s := by omega
  rw [hsub]
  have hstep : (fun k acc => Υ (s + q * p + k) * acc) =
      (fun k acc => Υ (s + k) * acc) := by
    funext k acc
    change Υ (s + q * p + k) * acc = Υ (s + k) * acc
    congr 1
    have heq : s + q * p + k = (s + k) + q * p := by ring
    rw [heq]
    exact (Function.Periodic.nat_mul hΥ q) (s + k)
  rw [hstep]

/-- Each period block of the transition matrix equals the monodromy matrix. -/
private theorem transMat_block (η p : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ)
    (hΥ : ∀ t : ℕ, Υ (t + p) = Υ t) (q : ℕ) :
    transMat η Υ ((q + 1) * p) (q * p) = monodromy η Υ p := by
  have h1 : (q + 1) * p = p + q * p := by ring
  have h2 : q * p = 0 + q * p := by ring
  rw [h1]
  nth_rewrite 2 [h2]
  exact transMat_shift η p Υ hΥ p 0 q

/-- The transition matrix over `q` periods is the `q`-th power of the monodromy. -/
private theorem transMat_pow (η p : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ)
    (hΥ : ∀ t : ℕ, Υ (t + p) = Υ t) (q : ℕ) :
    transMat η Υ (q * p) 0 = (monodromy η Υ p) ^ q := by
  induction q with
  | zero => rw [Nat.zero_mul, transMat_self, pow_zero]
  | succ q IH =>
    have hle : q * p ≤ (q + 1) * p := by rw [add_mul, one_mul]; omega
    have hcomp := transMat_comp η Υ ((q + 1) * p) (q * p) 0 (Nat.zero_le _) hle
    rw [transMat_block η p Υ hΥ q, IH] at hcomp
    rw [← hcomp, pow_succ']

/-- Closed form of a solution from its initial value and the forcing history. -/
private theorem solution_formula (η : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ)
    (Λ : ℕ → (Fin η → ℝ)) (x : ℕ → (Fin η → ℝ)) (hx : IsSolution η Υ Λ x)
    (t : ℕ) :
    x t = transMat η Υ t 0 *ᵥ x 0 +
      ∑ s ∈ Finset.range t, transMat η Υ t (s + 1) *ᵥ Λ s := by
  induction t with
  | zero => simp [transMat_self]
  | succ t IHt =>
    have hsum : (∑ s ∈ Finset.range t, transMat η Υ (t + 1) (s + 1) *ᵥ Λ s) =
        Υ t *ᵥ (∑ s ∈ Finset.range t, transMat η Υ t (s + 1) *ᵥ Λ s) := by
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl (fun s hs => by
        have hs' := Finset.mem_range.mp hs
        have hst : s + 1 ≤ t := by omega
        rw [transMat_succ η Υ t (s + 1) hst, Matrix.mulVec_mulVec])
    have hx' := hx t
    rw [hx', IHt, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← transMat_succ η Υ t 0 (Nat.zero_le t), Finset.sum_range_succ, transMat_self,
      Matrix.one_mulVec, hsum]
    abel

/-- Solutions are unique given their initial value. -/
private theorem solution_unique_of_init (η : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ)
    (Λ : ℕ → (Fin η → ℝ)) (x y : ℕ → (Fin η → ℝ)) (hx : IsSolution η Υ Λ x)
    (hy : IsSolution η Υ Λ y) (h0 : x 0 = y 0) : x = y := by
  funext t
  induction t with
  | zero => exact h0
  | succ t IH =>
    have hx' := hx t
    have hy' := hy t
    rw [hx', hy', IH]

/-- Shifting a solution by one period gives another solution. -/
private theorem solution_shift (η p : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ)
    (Λ : ℕ → (Fin η → ℝ)) (x : ℕ → (Fin η → ℝ))
    (hΥ : ∀ t : ℕ, Υ (t + p) = Υ t) (hΛ : ∀ t : ℕ, Λ (t + p) = Λ t)
    (hx : IsSolution η Υ Λ x) : IsSolution η Υ Λ (fun t => x (t + p)) := by
  intro t
  have heq : t + 1 + p = (t + p) + 1 := by omega
  have hx' := hx (t + p)
  change x (t + 1 + p) = Υ t *ᵥ x (t + p) + Λ t
  rw [heq, hx', hΥ t, hΛ t]

/-- Entrywise nonnegativity is preserved by matrix multiplication. -/
private theorem mul_nonneg_of_nonneg (η : ℕ) (A B : Matrix (Fin η) (Fin η) ℝ)
    (hA : ∀ i j : Fin η, 0 ≤ A i j) (hB : ∀ i j : Fin η, 0 ≤ B i j) (i j : Fin η) :
    0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hA i k) (hB k j))

/-- Entrywise nonnegativity is preserved by matrix-vector multiplication. -/
private theorem mulVec_nonneg_of_nonneg (η : ℕ) (M : Matrix (Fin η) (Fin η) ℝ)
    (v : Fin η → ℝ) (hM : ∀ i j : Fin η, 0 ≤ M i j) (hv : ∀ i : Fin η, 0 ≤ v i)
    (i : Fin η) : 0 ≤ (M *ᵥ v) i := by
  rw [Matrix.mulVec_apply_eq_sum]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hM i j) (hv j))

/-- A spectral radius below one forces `1 - Φ` to be invertible over the reals. -/
private theorem isUnit_det_one_sub_monodromy (η p : ℕ)
    (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ)
    (hρ : spectralRadius ℂ ((monodromy η Υ p).map (algebraMap ℝ ℂ)) < 1) :
    IsUnit (1 - monodromy η Υ p).det := by
  have h1 : (1 : ℂ) ∉ spectrum ℂ ((monodromy η Υ p).map (algebraMap ℝ ℂ)) := by
    intro hmem
    have hle : (‖(1 : ℂ)‖₊ : ℝ≥0∞) ≤
        spectralRadius ℂ ((monodromy η Υ p).map (algebraMap ℝ ℂ)) := by
      rw [spectralRadius_eq_of_unital]
      have h2 : (‖(1 : ℂ)‖₊ : ℝ≥0∞) ≤
          iSup (fun _ : (1 : ℂ) ∈ spectrum ℂ ((monodromy η Υ p).map (algebraMap ℝ ℂ)) =>
            (‖(1 : ℂ)‖₊ : ℝ≥0∞)) :=
        le_iSup (fun _ : (1 : ℂ) ∈ spectrum ℂ ((monodromy η Υ p).map (algebraMap ℝ ℂ)) =>
          (‖(1 : ℂ)‖₊ : ℝ≥0∞)) hmem
      have h3 : (iSup (fun _ : (1 : ℂ) ∈ spectrum ℂ ((monodromy η Υ p).map
          (algebraMap ℝ ℂ)) => (‖(1 : ℂ)‖₊ : ℝ≥0∞))) ≤
          ⨆ k ∈ spectrum ℂ ((monodromy η Υ p).map (algebraMap ℝ ℂ)),
            (‖k‖₊ : ℝ≥0∞) :=
        le_iSup (fun k : ℂ => iSup (fun _ : k ∈ spectrum ℂ ((monodromy η Υ p).map
          (algebraMap ℝ ℂ)) => (‖k‖₊ : ℝ≥0∞))) 1
      exact h2.trans h3
    have h1' : (‖(1 : ℂ)‖₊ : ℝ≥0∞) = 1 := by simp
    rw [h1'] at hle
    exact not_lt_of_ge hle hρ
  have hU' : IsUnit (algebraMap ℂ (Matrix (Fin η) (Fin η) ℂ) 1 -
      (monodromy η Υ p).map (algebraMap ℝ ℂ)) :=
    of_not_not ((spectrum.mem_iff).not.mp h1)
  rw [map_one] at hU'
  have hC := (Matrix.isUnit_iff_isUnit_det _).mp hU'
  have hmap : (1 - monodromy η Υ p).map (algebraMap ℝ ℂ) =
      1 - (monodromy η Υ p).map (algebraMap ℝ ℂ) := by
    have h := map_sub (algebraMap ℝ ℂ).mapMatrix (1 : Matrix (Fin η) (Fin η) ℝ)
      (monodromy η Υ p)
    rw [map_one, RingHom.mapMatrix_apply] at h
    exact h
  rw [← hmap] at hC
  have hmd := RingHom.map_det (algebraMap ℝ ℂ) (1 - monodromy η Υ p)
  rw [RingHom.mapMatrix_apply] at hmd
  rw [← hmd] at hC
  have hne : algebraMap ℝ ℂ (1 - monodromy η Υ p).det ≠ 0 :=
    isUnit_iff_ne_zero.mp hC
  have hd0 : (1 - monodromy η Υ p).det ≠ 0 := fun hd => hne (by rw [hd, map_zero])
  exact isUnit_iff_ne_zero.mpr hd0

/-- Complexification preserves the operator norm of a real matrix. -/
private theorem opNNNorm_map_algebraMap (η : ℕ) (M : Matrix (Fin η) (Fin η) ℝ) :
    ‖M.map (algebraMap ℝ ℂ)‖₊ = ‖M‖₊ := by
  have hnorm : ∀ x : ℝ, ‖algebraMap ℝ ℂ x‖₊ = ‖x‖₊ := fun x => nnNorm_algebraMap' ℂ x
  rw [Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def]
  refine Finset.sup_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Matrix.map_apply]
  exact hnorm _

/-- Complexification preserves the operator norm of a real matrix. -/
private theorem opNorm_map_algebraMap (η : ℕ) (M : Matrix (Fin η) (Fin η) ℝ) :
    ‖M.map (algebraMap ℝ ℂ)‖ = ‖M‖ := by
  have h := opNNNorm_map_algebraMap η M
  rw [← coe_nnNorm, ← coe_nnNorm, h]

/-- The Gelfand radius of the complexified monodromy is below one. -/
private theorem gelfandRadius_monodromy_lt_one (η p : ℕ)
    (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ)
    (hρ : spectralRadius ℂ ((monodromy η Υ p).map (algebraMap ℝ ℂ)) < 1) :
    gelfandRadius ((monodromy η Υ p).map (algebraMap ℝ ℂ)) < 1 := by
  have h := hρ
  rw [spectrum.spectralRadius_eq_gelfandRadius] at h
  exact ENNReal.ofReal_lt_one.mp h

/-- **Periodic orbit of a periodically forced linear difference equation.**
Let `p ≥ 1` and let `Υ (t)` be a nonnegative `η × η` real matrix and `Λ (t)` a nonnegative
real `η`-vector, both `p`-periodic. If every eigenvalue of the monodromy matrix `Φ = Φ (p, 0)` lies
strictly inside the unit circle, i.e. `ρ (Φ) < 1`, then the system
`x (t + 1) = Υ t *ᵥ x t + Λ t` has a unique `p`-periodic solution `x⋆` with initial
value `x⋆ 0 = (1 - Φ)⁻¹ *ᵥ ∑ s ∈ Finset.range p, Φ (p, s + 1) *ᵥ Λ s`, every solution
satisfies `x t - x⋆ t → 0` geometrically as `t → ∞`, and `x⋆ ≥ 0`.

The spectral radius is that of the complexification,
`spectralRadius ℂ (Φ.map (algebraMap ℝ ℂ))`, and `(1 - Φ)⁻¹` is `Matrix.inv`,
which is totalized at singular matrices.

Source: N. Chitnis, D. Hardy and T. Smith, "A periodically-forced mathematical model
for the seasonal dynamics of malaria in mosquitoes", Bulletin of Mathematical Biology
(2012), Section 2, Theorem 2.1 (proved via Cushing's theorem on periodic difference
equations), https://doi.org/10.1007/s11538-011-9710-0. -/
public theorem forced_linear_recurrence_periodic_orbit
    (η p : ℕ) (hp : 1 ≤ p)
    (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ) (Λ : ℕ → (Fin η → ℝ))
    (hΥ : ∀ (t : ℕ), Υ (t + p) = Υ t) (hΛ : ∀ (t : ℕ), Λ (t + p) = Λ t)
    (hΥ_nonneg : ∀ (t : ℕ) (i j : Fin η), 0 ≤ Υ t i j)
    (hΛ_nonneg : ∀ (t : ℕ) (i : Fin η), 0 ≤ Λ t i)
    (hρ : spectralRadius ℂ ((monodromy η Υ p).map (algebraMap ℝ ℂ)) < 1) :
    ∃ xstar : ℕ → (Fin η → ℝ),
      IsSolution η Υ Λ xstar ∧ Function.Periodic xstar p ∧
      xstar 0 = (1 - monodromy η Υ p)⁻¹ *ᵥ
        (∑ s ∈ Finset.range p, transMat η Υ p (s + 1) *ᵥ Λ s) ∧
      (∀ x : ℕ → (Fin η → ℝ), IsSolution η Υ Λ x →
        ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
          ∀ (t : ℕ) (i : Fin η), |x t i - xstar t i| ≤ C * r ^ t) ∧
      (∀ (t : ℕ) (i : Fin η), 0 ≤ xstar t i) ∧
      ∀ y : ℕ → (Fin η → ℝ), IsSolution η Υ Λ y → Function.Periodic y p → y = xstar := by
  set Φ : Matrix (Fin η) (Fin η) ℝ := monodromy η Υ p with hΦ
  set b : Fin η → ℝ :=
    ∑ s ∈ Finset.range p, transMat η Υ p (s + 1) *ᵥ Λ s with hb
  have hdet : IsUnit ((1 - Φ).det) := isUnit_det_one_sub_monodromy η p Υ hρ
  set x0 : Fin η → ℝ := (1 - Φ)⁻¹ *ᵥ b with hx0
  have hfix : x0 = Φ *ᵥ x0 + b := by
    have hmul : (1 - Φ) * (1 - Φ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    have h1 : (1 - Φ) *ᵥ x0 = b := by
      rw [hx0, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    have h2 : (1 - Φ) *ᵥ x0 = x0 - Φ *ᵥ x0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have h3 : x0 - Φ *ᵥ x0 = b := by rw [← h2, h1]
    have h4 := sub_eq_iff_eq_add.mp h3
    rwa [add_comm b (Φ *ᵥ x0)] at h4
  set xstar : ℕ → (Fin η → ℝ) := fun t =>
    Nat.rec (motive := fun _ => Fin η → ℝ) x0 (fun t xt => Υ t *ᵥ xt + Λ t) t with
    hxstar_def
  have hxstar_sol : IsSolution η Υ Λ xstar := fun t => rfl
  have hxstar0 : xstar 0 = x0 := rfl
  have hxstar_p : xstar p = Φ *ᵥ xstar 0 + b :=
    solution_formula η Υ Λ xstar hxstar_sol p
  have hxstar_p0 : xstar p = xstar 0 := by rw [hxstar_p, hxstar0, ← hfix]
  have hper : Function.Periodic xstar p := by
    have hshift := solution_shift η p Υ Λ xstar hΥ hΛ hxstar_sol
    have h0 : (fun t => xstar (t + p)) 0 = xstar 0 := by
      change xstar (0 + p) = xstar 0
      rw [zero_add]
      exact hxstar_p0
    have heq := solution_unique_of_init η Υ Λ _ _ hshift hxstar_sol h0
    intro t
    exact congrFun heq t
  have hGal : gelfandRadius ((monodromy η Υ p).map (algebraMap ℝ ℂ)) < 1 :=
    gelfandRadius_monodromy_lt_one η p Υ hρ
  obtain ⟨s, hgs, hs1⟩ := exists_between hGal
  have hs0 : 0 < s := lt_of_le_of_lt (gelfandRadius_nonneg _) hgs
  obtain ⟨C0, hC0pos, hC0⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt
      ((monodromy η Υ p).map (algebraMap ℝ ℂ)) hgs
  have hRC : ∀ q : ℕ, ‖Φ ^ q‖ = ‖(Φ.map (algebraMap ℝ ℂ)) ^ q‖ := by
    intro q
    rw [← Matrix.map_pow, opNorm_map_algebraMap]
  have hconv : ∀ x : ℕ → (Fin η → ℝ), IsSolution η Υ Λ x →
      ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
        ∀ (t : ℕ) (i : Fin η), |x t i - xstar t i| ≤ C * r ^ t := by
    intro x hx
    have hp0 : p ≠ 0 := by omega
    obtain ⟨r0, _, hmax⟩ := Finset.exists_max_image (Finset.range p)
      (fun r => ‖transMat η Υ r 0‖) (Finset.nonempty_range_iff.mpr hp0)
    set M : ℝ := ‖transMat η Υ r0 0‖ with hM
    have hM0 : 0 ≤ M := norm_nonneg _
    set r : ℝ := s ^ ((p : ℝ)⁻¹) with hr_def
    have hr0 : 0 ≤ r := Real.rpow_nonneg (le_of_lt hs0) _
    have hr1 : r < 1 := by
      rw [hr_def]
      exact Real.rpow_lt_one (le_of_lt hs0) hs1
        (inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hp0))
    refine ⟨M * C0 * ‖x 0 - xstar 0‖ * s⁻¹, r, ?_, hr0, hr1, fun t i => ?_⟩
    · exact mul_nonneg (mul_nonneg (mul_nonneg hM0 (le_of_lt hC0pos)) (norm_nonneg _))
        (le_of_lt (inv_pos.mpr hs0))
    · have htp := Nat.div_add_mod t p
      set q := t / p with hq
      set rem := t % p with hrem_def
      clear hq hrem_def
      have hrem : rem < p := Nat.mod_lt t (by omega)
      have htform : t = rem + q * p := by
        rw [mul_comm q p]
        omega
      have hle : p * q ≤ t := by omega
      have hdecomp : transMat η Υ t 0 = transMat η Υ t (p * q) * Φ ^ q := by
        have hcomp := transMat_comp η Υ t (p * q) 0 (Nat.zero_le _) hle
        have hpow : transMat η Υ (q * p) 0 = Φ ^ q := transMat_pow η p Υ hΥ q
        rw [mul_comm q p] at hpow
        rw [← hcomp, hpow]
      have hrem_eq : transMat η Υ t (p * q) = transMat η Υ rem 0 := by
        have hshift := transMat_shift η p Υ hΥ rem 0 q
        rw [htform]
        have h2 : p * q = 0 + q * p := by ring
        rw [h2]
        exact hshift
      have hA : ‖transMat η Υ t (p * q)‖ ≤ M := by
        rw [hrem_eq]
        exact hmax rem (Finset.mem_range.mpr hrem)
      have hB : ‖Φ ^ q‖ ≤ C0 * s ^ q := by
        rw [hRC q]
        exact hC0 q
      have hnorm_trans : ‖transMat η Υ t 0‖ ≤ M * (C0 * s ^ q) := by
        rw [hdecomp]
        exact (norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) hM0)
      have hd : ∀ u : ℕ, x (u + 1) - xstar (u + 1) = Υ u *ᵥ (x u - xstar u) := by
        intro u
        have hx' := hx u
        have hxs' := hxstar_sol u
        rw [hx', hxs', Matrix.mulVec_sub]
        abel
      have hdt : ∀ u : ℕ, x u - xstar u = transMat η Υ u 0 *ᵥ (x 0 - xstar 0) := by
        intro u
        induction u with
        | zero => rw [transMat_self, Matrix.one_mulVec]
        | succ u IH =>
          rw [hd u, IH, Matrix.mulVec_mulVec,
            ← transMat_succ η Υ u 0 (Nat.zero_le u)]
      have hnorm_d : ‖x t - xstar t‖ ≤ M * (C0 * s ^ q) * ‖x 0 - xstar 0‖ := by
        rw [hdt t]
        exact (Matrix.linfty_opNorm_mulVec _ _).trans
          (mul_le_mul_of_nonneg_right hnorm_trans (norm_nonneg _))
      have hpt : |x t i - xstar t i| ≤ ‖x t - xstar t‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (x t - xstar t) i
      have hexp : (p : ℝ)⁻¹ * (t : ℝ) ≤ (q : ℝ) + 1 := by
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
        rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hpR, add_mul, one_mul]
        have h3 : t ≤ q * p + p := by
          rw [mul_comm q p]
          omega
        exact_mod_cast h3
      have hexp' : (p : ℝ)⁻¹ * (t : ℝ) - 1 ≤ (q : ℝ) := by linarith [hexp]
      have hpow_le : s ^ ((q : ℕ) : ℝ) ≤ s ^ ((p : ℝ)⁻¹ * (t : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hs0 (le_of_lt hs1) hexp'
      have hsplit : s ^ ((p : ℝ)⁻¹ * (t : ℝ) - 1) =
          s⁻¹ * s ^ ((p : ℝ)⁻¹ * (t : ℝ)) := by
        rw [Real.rpow_sub hs0, Real.rpow_one, div_eq_inv_mul, mul_comm]
      have hr_eq : r ^ ((t : ℕ) : ℝ) = s ^ ((p : ℝ)⁻¹ * (t : ℝ)) := by
        rw [hr_def, ← Real.rpow_mul (le_of_lt hs0)]
      have hsq : s ^ q ≤ s⁻¹ * r ^ t := by
        rw [← Real.rpow_natCast s q, ← Real.rpow_natCast r t, hr_eq, ← hsplit]
        exact hpow_le
      refine hpt.trans (hnorm_d.trans ?_)
      rw [show M * C0 * ‖x 0 - xstar 0‖ * s⁻¹ * r ^ t =
        M * (C0 * (s⁻¹ * r ^ t)) * ‖x 0 - xstar 0‖ by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (le_of_lt hC0pos)) hM0)
        (norm_nonneg _)
  have hb_nonneg : ∀ i : Fin η, 0 ≤ b i := by
    intro i
    rw [hb, Finset.sum_apply]
    exact Finset.sum_nonneg (fun s _ =>
      mulVec_nonneg_of_nonneg η _ _ (transMat_nonneg η Υ hΥ_nonneg p (s + 1))
        (hΛ_nonneg s) i)
  have hΦ_nonneg : ∀ i j : Fin η, 0 ≤ Φ i j :=
    transMat_nonneg η Υ hΥ_nonneg p 0
  have hpow_nonneg : ∀ (q : ℕ) (i j : Fin η), 0 ≤ (Φ ^ q) i j := by
    intro q
    induction q with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> positivity
    | succ q IH =>
      intro i j
      rw [pow_succ]
      exact mul_nonneg_of_nonneg η _ _ IH hΦ_nonneg i j
  have hS_nonneg : ∀ (k : ℕ) (i : Fin η),
      0 ≤ (∑ j ∈ Finset.range k, (Φ ^ j) *ᵥ b) i := by
    intro k i
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg (fun j _ =>
      mulVec_nonneg_of_nonneg η _ _ (hpow_nonneg j) hb_nonneg i)
  have hiter : ∀ k : ℕ, x0 = (Φ ^ k) *ᵥ x0 + ∑ j ∈ Finset.range k, (Φ ^ j) *ᵥ b := by
    intro k
    induction k with
    | zero => rw [pow_zero, Matrix.one_mulVec, Finset.sum_range_zero, add_zero]
    | succ k IH =>
      have hSk : (∑ j ∈ Finset.range (k + 1), (Φ ^ j) *ᵥ b) =
          Φ *ᵥ (∑ j ∈ Finset.range k, (Φ ^ j) *ᵥ b) + b := by
        rw [Finset.sum_range_succ', pow_zero, Matrix.one_mulVec]
        congr 1
        rw [Matrix.mulVec_sum]
        exact Finset.sum_congr rfl (fun j _ => by rw [pow_succ', Matrix.mulVec_mulVec])
      rw [hSk, pow_succ', ← Matrix.mulVec_mulVec, ← add_assoc, ← Matrix.mulVec_add, ← IH]
      exact hfix
  have hlim : ∀ i : Fin η, Filter.Tendsto (fun k : ℕ => ((Φ ^ k) *ᵥ x0) i) Filter.atTop
      (𝓝 0) := by
    intro i
    refine squeeze_zero_norm (a := fun k : ℕ => (C0 * ‖x0‖) * s ^ k) ?_ ?_
    · intro k
      have hqk : ‖(Φ ^ k)‖ ≤ C0 * s ^ k := by
        rw [hRC k]
        exact hC0 k
      calc ‖(((Φ ^ k) *ᵥ x0) i)‖ ≤ ‖((Φ ^ k) *ᵥ x0)‖ := norm_le_pi_norm _ _
        _ ≤ ‖(Φ ^ k)‖ * ‖x0‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ (C0 * s ^ k) * ‖x0‖ := mul_le_mul_of_nonneg_right hqk (norm_nonneg _)
        _ = (C0 * ‖x0‖) * s ^ k := by ring
    · have h0 : Filter.Tendsto (fun k : ℕ => s ^ k) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hs0) hs1
      have hmul : Filter.Tendsto (fun k : ℕ => (C0 * ‖x0‖) * s ^ k) Filter.atTop
          (𝓝 ((C0 * ‖x0‖) * 0)) :=
        tendsto_const_nhds.mul h0
      rwa [mul_zero] at hmul
  have hx0_nonneg : ∀ i : Fin η, 0 ≤ x0 i := by
    intro i
    have hS : Filter.Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, (Φ ^ j) *ᵥ b) i)
        Filter.atTop (𝓝 (x0 i)) := by
      have hlim_i := hlim i
      have hsub : Filter.Tendsto (fun k : ℕ => x0 i - (((Φ ^ k) *ᵥ x0) i)) Filter.atTop
          (𝓝 (x0 i - 0)) :=
        tendsto_const_nhds.sub hlim_i
      rw [sub_zero] at hsub
      have heq : (fun k : ℕ => (∑ j ∈ Finset.range k, (Φ ^ j) *ᵥ b) i) =
          (fun k : ℕ => x0 i - (((Φ ^ k) *ᵥ x0) i)) := by
        funext k
        have hk : x0 i = (((Φ ^ k) *ᵥ x0) i) +
            (∑ j ∈ Finset.range k, (Φ ^ j) *ᵥ b) i :=
          congrFun (hiter k) i
        rw [hk]
        abel
      rw [heq]
      exact hsub
    exact ge_of_tendsto hS (Filter.Eventually.of_forall (fun k => hS_nonneg k i))
  have hxstar_nonneg : ∀ (t : ℕ) (i : Fin η), 0 ≤ xstar t i := by
    intro t
    induction t with
    | zero =>
      intro i
      rw [hxstar0]
      exact hx0_nonneg i
    | succ t IH =>
      intro i
      have h := hxstar_sol t
      rw [h]
      change 0 ≤ (Υ t *ᵥ xstar t) i + Λ t i
      exact add_nonneg (mulVec_nonneg_of_nonneg η _ _ (hΥ_nonneg t) IH i)
        (hΛ_nonneg t i)
  have huniq : ∀ y : ℕ → (Fin η → ℝ), IsSolution η Υ Λ y →
      Function.Periodic y p → y = xstar := by
    intro y hy hyPer
    have hper0 : y p = y 0 := by
      have h := hyPer 0
      rwa [zero_add] at h
    have hy0 : y 0 = Φ *ᵥ (y 0) + b := by
      have hform : y p = Φ *ᵥ (y 0) + b := solution_formula η Υ Λ y hy p
      rwa [hper0] at hform
    have hsub0 : (1 - Φ) *ᵥ (y 0 - x0) = 0 := by
      have e1 : (1 - Φ) *ᵥ (y 0) = b := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        nth_rewrite 1 [hy0]
        abel
      have e2 : (1 - Φ) *ᵥ x0 = b := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        nth_rewrite 1 [hfix]
        abel
      rw [Matrix.mulVec_sub, e1, e2, sub_self]
    have hy0x0 : y 0 - x0 = 0 := by
      have hinv : (1 - Φ)⁻¹ * (1 - Φ) = 1 := Matrix.nonsing_inv_mul _ hdet
      have hcongr : (1 - Φ)⁻¹ *ᵥ ((1 - Φ) *ᵥ (y 0 - x0)) = (1 - Φ)⁻¹ *ᵥ 0 :=
        congrArg _ hsub0
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at hcongr
      exact hcongr
    have hy0eq : y 0 = x0 := sub_eq_zero.mp hy0x0
    have hfin0 : y 0 = xstar 0 := by rw [hy0eq, ← hxstar0]
    exact solution_unique_of_init η Υ Λ y xstar hy hxstar_sol hfin0
  have hx0_eq : xstar 0 = (1 - Φ)⁻¹ *ᵥ b := rfl
  exact ⟨xstar, hxstar_sol, hper, hx0_eq, hconv, hxstar_nonneg, huniq⟩

end WantedExt.Biology.ForcedLinearRecurrencePeriodicOrbitWanted
