/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import MathlibExt.Analysis.Calculus.IntervalMinimizer
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Constructive initial-state identifiability of the TKF91 process

`WantedExt.Biology.TKF91IdentifiabilityWanted.constructive_initial_state_identifiability`
concerns transition laws `P` of the TKF91 edge process (`IsTKF91`): initial point masses, the
semigroup property and the backward equation for the edit generator `generator`, with
substitution rate `ν > 0`, insertion and deletion rates `0 < λ < μ` and a nucleotide law `π`.
It proves that:

* from `x`, at every time `t ≥ 0`, the length is integrable and its expectation is
  `|x| β(t) + γ (1 - β(t)) / (1 - γ)` (`beta`, `gamma`), so the expected length at `h ≥ 0`
  identifies `|x|` by the stated affine inverse;
* the probability that the first nucleotide is `σ` is Fan and Roch's formula in `eta`, `phi` and
  `psi`, with `psi > 0`;
* at `M` strictly increasing offsets after `h ≥ 0`, these probabilities identify a root sequence
  of length `M`: with `Ψ` diagonal and `V` Vandermonde, both invertible, the centered
  observations are `Ψ V Y` for the nucleotide indicator matrix `Y`, and `Y = V⁻¹ Ψ⁻¹ H`.

## Proof

The definitions are those of the wanted module, moved here with their full names. The proof
uses the initial point masses and the backward equation; it does not use the semigroup property.

1. **Comparison principle.** A subsolution `w` of the backward equation on `[0, T]` with
   `w(0, ·) ≤ 0` and `w ≤ C (1 + |x|)` is nonpositive. The function `e^{κt} (1 + |x|)²`, with
   `κ = 3λ + 1`, is a strict supersolution; a violation of `w ≤ ε e^{κt} (1 + |x|)²` can only
   occur at the finitely many shorter lists, and at the first such time the derivative and the
   generator contradict each other.
2. **Truncated expectations.** For `f ≥ 0` of linear growth in the length, each truncation
   `∑_{|y| ≤ K} f(y) P(t, x, y)` is a finite sum and solves the backward equation. If `G` solves
   it too, with `G(0) = f` and linear growth, the comparison principle puts the truncations below
   `G` and within `A e^{3λt} (1 + |x|)² / (K + 1)` of it, so `∑_y f(y) P(t, x, y) = G(t, x)`.
   No derivative is interchanged with an infinite sum.
3. **The two formulas** solve the backward equation. The generator acts explicitly on `r^{|x|}`
   and on the position-weighted counts `∑_i 1{x_i = σ} r^i`, and `η' = (1 - η)(μ - λη)`,
   `ψ' = -ψ (ν + μ + λ (1 - η))` and `φ = (1 - γη) - ψ / (1 - η)` close the computation.
4. **Identifiability.** `β > 0` inverts the length formula; `η` is strictly increasing, so the
   Vandermonde matrix is invertible, and `ψ > 0` makes `Ψ` invertible.

Fan and Roch derive the first-nucleotide formula (Lemma 1) probabilistically, from the
descendants of each link. The route through the backward equation in steps 1–3 is derived here.
-/

@[expose] public section

namespace WantedExt.Biology.TKF91IdentifiabilityWanted

open MeasureTheory
open scoped BigOperators

noncomputable section

local instance : MeasurableSpace (List (Fin 4)) := ⊤

/-- TKF91 generator: substitution by a draw from `π`, deletion, and insertion at every
site. Insertion index `0` is immediately after the immortal link. -/
def generator (ν lam μ : ℝ) (π : Fin 4 → ℝ)
    (f : List (Fin 4) → ℝ) (x : List (Fin 4)) : ℝ :=
  ν * (∑ i : Fin x.length, ∑ σ : Fin 4, π σ * (f (x.set i.val σ) - f x)) +
    μ * (∑ i : Fin x.length, (f (x.eraseIdx i.val) - f x)) +
    lam * (∑ i : Fin (x.length + 1), ∑ σ : Fin 4,
      π σ * (f (x.insertIdx i.val σ) - f x))

/-- Transition laws `P t x` of the TKF91 edge process, specified by three conditions: `P 0 x` is the
point mass at `x`; `P (s + t) x = (P s x).bind (P t)` for `s, t ≥ 0`; and for `t ≥ 0`, `u ↦ P u x y`
has derivative `generator ν lam μ π (fun z => (P t z y).toReal) x` at `t` within `[0, ∞)`.
Source: Fan–Roch, Definition 1. -/
structure IsTKF91 (P : ℝ → List (Fin 4) → PMF (List (Fin 4)))
    (ν lam μ : ℝ) (π : Fin 4 → ℝ) : Prop where
  initial : ∀ x, P 0 x = PMF.pure x
  semigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x,
    P (s + t) x = (P s x).bind (P t)
  backward : ∀ (x y : List (Fin 4)) (t : ℝ), 0 ≤ t →
    HasDerivWithinAt (fun u => (P u x y).toReal)
      (generator ν lam μ π (fun z => (P t z y).toReal) x) (Set.Ici 0) t

/-- Expected nucleotide count under the actual transition law from `x`. -/
def expectedLength (P : ℝ → List (Fin 4) → PMF (List (Fin 4)))
    (t : ℝ) (x : List (Fin 4)) : ℝ :=
  ∫ y, (y.length : ℝ) ∂(P t x).toMeasure

/-- Unconditional first-nucleotide event probability; the event excludes empty outcomes. -/
def firstNucleotideProb (P : ℝ → List (Fin 4) → PMF (List (Fin 4)))
    (t : ℝ) (x : List (Fin 4)) (σ : Fin 4) : ℝ :=
  ((P t x).toMeasure {y | y.head? = some σ}).toReal

/-- Insertion-to-deletion rate ratio. -/
def gamma (lam μ : ℝ) : ℝ := lam / μ

/-- `beta lam μ t = Real.exp (-(μ - lam) * t)`, the exponential factor in the expected-length
formula. -/
def beta (lam μ t : ℝ) : ℝ := Real.exp (-(μ - lam) * t)

/-- `eta lam μ t = (1 - Real.exp ((lam - μ) * t)) / (1 - gamma lam μ * Real.exp ((lam - μ) * t))`.
Fan–Roch read it as the probability that a normal link has died and left no descendant by time `t`.
-/
def eta (lam μ t : ℝ) : ℝ :=
  (1 - Real.exp ((lam - μ) * t)) / (1 - gamma lam μ * Real.exp ((lam - μ) * t))

/-- `phi ν lam μ t = (1 - gamma lam μ * eta lam μ t) * (Real.exp (-μ * t) * (1 - Real.exp (-ν *
t)) + (1 - Real.exp (-μ * t) - eta lam μ t)) / (1 - eta lam μ t)`, the coefficient of the
stationary-nucleotide term in Fan–Roch's first-nucleotide formula. -/
def phi (ν lam μ t : ℝ) : ℝ :=
  (1 - gamma lam μ * eta lam μ t) *
    (Real.exp (-μ * t) * (1 - Real.exp (-ν * t)) +
      (1 - Real.exp (-μ * t) - eta lam μ t)) / (1 - eta lam μ t)

/-- `psi ν lam μ t = (1 - gamma lam μ * eta lam μ t) * Real.exp (-(μ + ν) * t)`, the coefficient of
the root-nucleotide term in Fan–Roch's first-nucleotide formula. -/
def psi (ν lam μ t : ℝ) : ℝ :=
  (1 - gamma lam μ * eta lam μ t) * Real.exp (-(μ + ν) * t)

/-- Nucleotide indicator matrix, with zero-based root positions. -/
def nucleotideIndicators (M : ℕ) (x : Fin M → Fin 4) : Matrix (Fin M) (Fin 4) ℝ :=
  fun i σ => if x i = σ then 1 else 0

/-- Entry `(j, σ)` is `firstNucleotideProb P (h + t j) (List.ofFn x) σ - π σ * phi ν lam μ (h + t
j) * (1 - eta lam μ (h + t j) ^ M) - π σ * gamma lam μ * eta lam μ (h + t j)`: the first-nucleotide
probabilities at the shifted times minus the two stationary-nucleotide terms. -/
def centeredObservations (P : ℝ → List (Fin 4) → PMF (List (Fin 4)))
    (ν lam μ : ℝ) (π : Fin 4 → ℝ) (h : ℝ) (M : ℕ) (t : Fin M → ℝ)
    (x : Fin M → Fin 4) : Matrix (Fin M) (Fin 4) ℝ :=
  fun j σ => firstNucleotideProb P (h + t j) (List.ofFn x) σ -
    π σ * phi ν lam μ (h + t j) * (1 - eta lam μ (h + t j) ^ M) -
    π σ * gamma lam μ * eta lam μ (h + t j)

/-! ### The generator -/

section Generator

open Set Filter

variable {ν lam μ : ℝ} {π : Fin 4 → ℝ}

/-- The generator is linear. -/
private theorem generator_sub_mul (f g : List (Fin 4) → ℝ) (c : ℝ) (x : List (Fin 4)) :
    generator ν lam μ π (fun z => f z - c * g z) x =
      generator ν lam μ π f x - c * generator ν lam μ π g x := by
  unfold generator
  have e : ∀ z, (f z - c * g z) - (f x - c * g x) = (f z - f x) - c * (g z - g x) :=
    fun z => by ring
  simp only [e, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [mul_left_comm _ c]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [← Finset.mul_sum]
  ring

private theorem generator_const (c : ℝ) (x : List (Fin 4)) :
    generator ν lam μ π (fun _ => c) x = 0 := by
  simp [generator]

private theorem generator_add (f g : List (Fin 4) → ℝ) (x : List (Fin 4)) :
    generator ν lam μ π (fun z => f z + g z) x =
      generator ν lam μ π f x + generator ν lam μ π g x := by
  have h := generator_sub_mul (ν := ν) (lam := lam) (μ := μ) (π := π) f g (-1) x
  have e : (fun z => f z - -1 * g z) = fun z => f z + g z := funext fun z => by ring
  rw [e] at h
  rw [h]
  ring

private theorem generator_const_mul (c : ℝ) (f : List (Fin 4) → ℝ) (x : List (Fin 4)) :
    generator ν lam μ π (fun z => c * f z) x = c * generator ν lam μ π f x := by
  have h := generator_sub_mul (ν := ν) (lam := lam) (μ := μ) (π := π) (fun _ => 0) f (-c) x
  have e : (fun z => (fun _ => (0 : ℝ)) z - -c * f z) = fun z => c * f z :=
    funext fun z => by ring
  rw [e, generator_const] at h
  rw [h]
  ring

private theorem generator_finset_sum {ι : Type*} (s : Finset ι) (g : ι → List (Fin 4) → ℝ)
    (x : List (Fin 4)) :
    generator ν lam μ π (fun z => ∑ i ∈ s, g i z) x = ∑ i ∈ s, generator ν lam μ π (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using generator_const (ν := ν) (lam := lam) (μ := μ) (π := π) 0 x
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]
    exact generator_add _ _ x

/-- At a maximum, the generator is nonpositive. -/
private theorem generator_nonpos_of_le (hν : 0 ≤ ν) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hπ : ∀ σ, 0 ≤ π σ) {f : List (Fin 4) → ℝ} {x : List (Fin 4)} (h : ∀ z, f z ≤ f x) :
    generator ν lam μ π f x ≤ 0 := by
  unfold generator
  have h1 : ∑ i : Fin x.length, ∑ σ : Fin 4, π σ * (f (x.set i.val σ) - f x) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun σ _ =>
      mul_nonpos_of_nonneg_of_nonpos (hπ σ) (by linarith [h (x.set i.val σ)])
  have h2 : ∑ i : Fin x.length, (f (x.eraseIdx i.val) - f x) ≤ 0 :=
    Finset.sum_nonpos fun i _ => by linarith [h (x.eraseIdx i.val)]
  have h3 : ∑ i : Fin (x.length + 1), ∑ σ : Fin 4, π σ * (f (x.insertIdx i.val σ) - f x) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun σ _ =>
      mul_nonpos_of_nonneg_of_nonpos (hπ σ) (by linarith [h (x.insertIdx i.val σ)])
  have := mul_nonpos_of_nonneg_of_nonpos hν h1
  have := mul_nonpos_of_nonneg_of_nonpos hμ h2
  have := mul_nonpos_of_nonneg_of_nonpos hlam h3
  linarith

/-- The generator of the length: `λ (|x| + 1) - μ |x|`. -/
private theorem generator_length (hπ1 : ∑ σ, π σ = 1) (x : List (Fin 4)) :
    generator ν lam μ π (fun z => (z.length : ℝ)) x =
      lam * ((x.length : ℝ) + 1) - μ * x.length := by
  unfold generator
  have h1 : ∀ i : Fin x.length, ∀ σ : Fin 4,
      π σ * (((x.set i.val σ).length : ℝ) - x.length) = 0 := fun i σ => by simp
  have h2 : ∀ i : Fin x.length, (((x.eraseIdx i.val).length : ℝ) - x.length) = -1 := by
    intro i
    rw [List.length_eraseIdx_of_lt i.isLt]
    have : 1 ≤ x.length := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
      (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))
    push_cast [this]
    ring
  have h3 : ∀ i : Fin (x.length + 1), ∀ σ : Fin 4,
      π σ * (((x.insertIdx i.val σ).length : ℝ) - x.length) = π σ := by
    intro i σ
    rw [List.length_insertIdx_of_le_length (Nat.lt_succ_iff.mp i.isLt)]
    push_cast
    ring
  simp only [h1, h2, h3, Finset.sum_const_zero, mul_zero, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hπ1]
  push_cast
  ring

/-- The generator of `r ^ |x|`. -/
private theorem generator_pow_length (hπ1 : ∑ σ, π σ = 1) (r : ℝ) (x : List (Fin 4)) :
    generator ν lam μ π (fun z => r ^ z.length) x =
      μ * x.length * (r ^ (x.length - 1) - r ^ x.length) +
        lam * ((x.length : ℝ) + 1) * (r ^ (x.length + 1) - r ^ x.length) := by
  unfold generator
  have h1 : ∀ i : Fin x.length, ∀ σ : Fin 4,
      π σ * (r ^ (x.set i.val σ).length - r ^ x.length) = 0 := fun i σ => by simp
  have h2 : ∀ i : Fin x.length,
      r ^ (x.eraseIdx i.val).length - r ^ x.length = r ^ (x.length - 1) - r ^ x.length := by
    intro i
    rw [List.length_eraseIdx_of_lt i.isLt]
  have h3 : ∀ i : Fin (x.length + 1), ∀ σ : Fin 4,
      π σ * (r ^ (x.insertIdx i.val σ).length - r ^ x.length) =
        π σ * (r ^ (x.length + 1) - r ^ x.length) := by
    intro i σ
    rw [List.length_insertIdx_of_le_length (Nat.lt_succ_iff.mp i.isLt)]
  simp only [h1, h2, h3, Finset.sum_const_zero, mul_zero, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, hπ1, one_mul]
  push_cast
  ring

/-- The generator of `(1 + |x|)²` is at most `3 λ (1 + |x|)²`. -/
private theorem generator_sq_le (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (hπ1 : ∑ σ, π σ = 1)
    (x : List (Fin 4)) :
    generator ν lam μ π (fun z => (1 + (z.length : ℝ)) ^ 2) x ≤
      3 * lam * (1 + (x.length : ℝ)) ^ 2 := by
  unfold generator
  have h1 : ∀ i : Fin x.length, ∀ σ : Fin 4,
      π σ * ((1 + ((x.set i.val σ).length : ℝ)) ^ 2 - (1 + (x.length : ℝ)) ^ 2) = 0 := by
    intro i σ
    simp
  have h2 : ∀ i : Fin x.length,
      (1 + ((x.eraseIdx i.val).length : ℝ)) ^ 2 - (1 + (x.length : ℝ)) ^ 2 ≤ 0 := by
    intro i
    have hl : (x.eraseIdx i.val).length ≤ x.length := List.length_eraseIdx_le _ _
    have : ((x.eraseIdx i.val).length : ℝ) ≤ x.length := by exact_mod_cast hl
    nlinarith [(Nat.cast_nonneg (x.eraseIdx i.val).length : (0 : ℝ) ≤ _)]
  have h3 : ∀ i : Fin (x.length + 1), ∀ σ : Fin 4,
      π σ * ((1 + ((x.insertIdx i.val σ).length : ℝ)) ^ 2 - (1 + (x.length : ℝ)) ^ 2) =
        π σ * (2 * x.length + 3) := by
    intro i σ
    rw [List.length_insertIdx_of_le_length (Nat.lt_succ_iff.mp i.isLt)]
    push_cast
    ring
  simp only [h1, Finset.sum_const_zero, mul_zero, zero_add, h3]
  have hS : ∑ i : Fin (x.length + 1), ∑ σ : Fin 4, π σ * (2 * (x.length : ℝ) + 3) =
      (x.length + 1) * (2 * x.length + 3) := by
    simp only [← Finset.sum_mul, hπ1, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hS]
  have hD := mul_nonpos_of_nonneg_of_nonpos hμ
    (Finset.sum_nonpos (s := Finset.univ) fun i _ => h2 i)
  have hn : (0 : ℝ) ≤ x.length := Nat.cast_nonneg _
  have hq : 0 ≤ lam * ((x.length : ℝ) * (x.length + 1)) := mul_nonneg hlam (by positivity)
  nlinarith

end Generator

/-! ### Position-weighted counts -/

section Sites

/-- The position-weighted count `S(x) = ∑_i 1{x_i = σ} r^i`, by recursion. -/
private noncomputable def siteSum (r : ℝ) (σ : Fin 4) : List (Fin 4) → ℝ
  | [] => 0
  | a :: x => (if a = σ then 1 else 0) + r * siteSum r σ x

/-- Its derivative in `r`. -/
private noncomputable def siteSumDeriv (r : ℝ) (σ : Fin 4) : List (Fin 4) → ℝ
  | [] => 0
  | _ :: x => siteSum r σ x + r * siteSumDeriv r σ x

private theorem siteSum_eq (r : ℝ) (σ : Fin 4) (x : List (Fin 4)) :
    siteSum r σ x = ∑ i : Fin x.length, (if x.get i = σ then 1 else 0) * r ^ i.val := by
  induction x with
  | nil => simp [siteSum]
  | cons a x ih =>
    rw [siteSum, ih]
    change _ = ∑ i : Fin (x.length + 1), (if (a :: x).get i = σ then 1 else 0) * r ^ i.val
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, List.get_eq_getElem, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, pow_succ, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Deletions: `∑_i S(x without x_i) = (|x| - 1) S(x) + (1 - r) S'(x)`. -/
private theorem sum_siteSum_eraseIdx (r : ℝ) (σ : Fin 4) (x : List (Fin 4)) :
    ∑ i : Fin x.length, siteSum r σ (x.eraseIdx i.val) =
      ((x.length : ℝ) - 1) * siteSum r σ x + (1 - r) * siteSumDeriv r σ x := by
  induction x with
  | nil => simp [siteSum, siteSumDeriv]
  | cons a x ih =>
    rw [List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.eraseIdx_cons_zero, Fin.val_succ, List.eraseIdx_cons_succ,
      siteSum, siteSumDeriv, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- Substitutions: `∑_i ∑_τ π_τ S(x with x_i := τ) = (|x| - 1) S(x) + π_σ ∑_{i<|x|} r^i`. -/
private theorem sum_siteSum_set (r : ℝ) (σ : Fin 4) (π : Fin 4 → ℝ) (hπ1 : ∑ τ, π τ = 1)
    (x : List (Fin 4)) :
    ∑ i : Fin x.length, ∑ τ : Fin 4, π τ * siteSum r σ (x.set i.val τ) =
      ((x.length : ℝ) - 1) * siteSum r σ x + π σ * ∑ i ∈ Finset.range x.length, r ^ i := by
  induction x with
  | nil => simp [siteSum]
  | cons a x ih =>
    rw [List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.set_cons_zero, Fin.val_succ, List.set_cons_succ, siteSum,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ1, one_mul]
    have hσ : ∑ τ : Fin 4, π τ * (if τ = σ then 1 else 0) = π σ := by simp
    have hc : ∀ c : ℝ, ∑ τ : Fin 4, π τ * c = c := fun c => by rw [← Finset.sum_mul, hπ1, one_mul]
    have hr : ∀ i : Fin x.length, ∑ τ : Fin 4, π τ * (r * siteSum r σ (x.set i.val τ)) =
        r * ∑ τ : Fin 4, π τ * siteSum r σ (x.set i.val τ) := fun i => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    simp only [hσ, hr, ← Finset.mul_sum, ih, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_range_succ', pow_succ, pow_zero]
    rw [← Finset.sum_mul]
    push_cast
    ring

/-- Insertions: `∑_{i ≤ |x|} ∑_τ π_τ S(x with τ inserted at i)
  = (|x| + 1) S(x) + π_σ ∑_{i ≤ |x|} r^i - (1 - r) (r S'(x) + S(x))`. -/
private theorem sum_siteSum_insertIdx (r : ℝ) (σ : Fin 4) (π : Fin 4 → ℝ) (hπ1 : ∑ τ, π τ = 1)
    (x : List (Fin 4)) :
    ∑ i : Fin (x.length + 1), ∑ τ : Fin 4, π τ * siteSum r σ (x.insertIdx i.val τ) =
      ((x.length : ℝ) + 1) * siteSum r σ x + π σ * ∑ i ∈ Finset.range (x.length + 1), r ^ i -
        (1 - r) * (r * siteSumDeriv r σ x + siteSum r σ x) := by
  have hσ : ∑ τ : Fin 4, π τ * (if τ = σ then 1 else 0) = π σ := by simp
  have hc : ∀ c : ℝ, ∑ τ : Fin 4, π τ * c = c := fun c => by rw [← Finset.sum_mul, hπ1, one_mul]
  induction x with
  | nil =>
    simp [siteSum, siteSumDeriv, List.insertIdx_zero]
  | cons a x ih =>
    rw [List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.insertIdx_zero, Fin.val_succ, List.insertIdx_succ_cons,
      siteSum, siteSumDeriv, mul_add, Finset.sum_add_distrib, hσ, hc]
    have hr : ∀ i : Fin (x.length + 1), ∑ τ : Fin 4, π τ * (r * siteSum r σ (x.insertIdx i.val τ)) =
        r * ∑ τ : Fin 4, π τ * siteSum r σ (x.insertIdx i.val τ) := fun i => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    simp only [hr, ← Finset.mul_sum, ih, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_range_succ' (fun i => r ^ i) (x.length + 1),
      pow_succ, pow_zero]
    rw [← Finset.sum_mul]
    push_cast
    ring

variable {ν lam μ : ℝ} {π : Fin 4 → ℝ}

/-- The generator of the position-weighted count `S`, with `S'` its derivative in `r`. -/
private theorem generator_siteSum (hπ1 : ∑ τ, π τ = 1) (r : ℝ) (σ : Fin 4) (x : List (Fin 4)) :
    generator ν lam μ π (siteSum r σ) x =
      ν * (π σ * ∑ i ∈ Finset.range x.length, r ^ i - siteSum r σ x) +
      μ * ((1 - r) * siteSumDeriv r σ x - siteSum r σ x) +
      lam * (π σ * ∑ i ∈ Finset.range (x.length + 1), r ^ i -
        (1 - r) * (r * siteSumDeriv r σ x + siteSum r σ x)) := by
  unfold generator
  have hc : ∀ c : ℝ, ∑ τ : Fin 4, π τ * c = c := fun c => by
    rw [← Finset.sum_mul, hπ1, one_mul]
  have e1 : ∑ i : Fin x.length, ∑ τ : Fin 4, π τ * (siteSum r σ (x.set i.val τ) - siteSum r σ x) =
      π σ * ∑ i ∈ Finset.range x.length, r ^ i - siteSum r σ x := by
    simp only [mul_sub, Finset.sum_sub_distrib, hc, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_siteSum_set r σ π hπ1 x]
    ring
  have e2 : ∑ i : Fin x.length, (siteSum r σ (x.eraseIdx i.val) - siteSum r σ x) =
      (1 - r) * siteSumDeriv r σ x - siteSum r σ x := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_siteSum_eraseIdx r σ x]
    ring
  have e3 : ∑ i : Fin (x.length + 1), ∑ τ : Fin 4,
      π τ * (siteSum r σ (x.insertIdx i.val τ) - siteSum r σ x) =
      π σ * ∑ i ∈ Finset.range (x.length + 1), r ^ i -
        (1 - r) * (r * siteSumDeriv r σ x + siteSum r σ x) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hc, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_siteSum_insertIdx r σ π hπ1 x]
    push_cast
    ring
  rw [e1, e2, e3]

end Sites

/-! ### The comparison principle -/

section Comparison

open Set Filter

variable {ν lam μ : ℝ} {π : Fin 4 → ℝ}

/-- The lists of length less than `R`, as a finite set. -/
private noncomputable def shortLists (R : ℕ) : Finset (List (Fin 4)) :=
  (Finset.range R).biUnion fun k => (Finset.univ : Finset (Fin k → Fin 4)).image List.ofFn

private theorem mem_shortLists {R : ℕ} {x : List (Fin 4)} : x ∈ shortLists R ↔ x.length < R := by
  constructor
  · intro hx
    simp only [shortLists, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    obtain ⟨k, hk, v, rfl⟩ := hx
    simpa using hk
  · intro hx
    simp only [shortLists, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨x.length, hx, x.get, List.ofFn_get x⟩

/-- **Comparison principle for the backward equation.** A subsolution of the backward equation
on `[0, T]` with linear growth in the length and nonpositive initial values stays
nonpositive. -/
private theorem nonpos_of_subsolution (hν : 0 ≤ ν) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hπ : ∀ σ, 0 ≤ π σ) (hπ1 : ∑ σ, π σ = 1) {w w' : ℝ → List (Fin 4) → ℝ} {T : ℝ}
    (hd : ∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => w s x) (w' t x) (Ici 0) t)
    (hsub : ∀ x, ∀ t ∈ Icc 0 T, w' t x ≤ generator ν lam μ π (w t) x)
    (h0 : ∀ x, w 0 x ≤ 0) (C : ℝ) (hC : ∀ t ∈ Icc 0 T, ∀ x, w t x ≤ C * (1 + x.length)) :
    ∀ t ∈ Icc 0 T, ∀ x, w t x ≤ 0 := by
  classical
  set κ : ℝ := 3 * lam + 1 with hκ
  let ψ : ℝ → List (Fin 4) → ℝ := fun t z => Real.exp (κ * t) * (1 + (z.length : ℝ)) ^ 2
  have hψpos : ∀ t z, 0 < ψ t z := fun t z => by positivity
  have hψge : ∀ t, 0 ≤ t → ∀ z, (1 + (z.length : ℝ)) ^ 2 ≤ ψ t z := fun t ht z => by
    have : 1 ≤ Real.exp (κ * t) := Real.one_le_exp (by positivity)
    have h2 : 0 ≤ (1 + (z.length : ℝ)) ^ 2 := by positivity
    simp only [ψ]
    nlinarith
  suffices key : ∀ ε, 0 < ε → ∀ t ∈ Icc 0 T, ∀ x, w t x ≤ ε * ψ t x by
    intro t ht x
    by_contra hpos
    push Not at hpos
    have hε : 0 < w t x / (2 * ψ t x) := div_pos hpos (by linarith [hψpos t x])
    have key' := key _ hε t ht x
    have e : w t x / (2 * ψ t x) * ψ t x = w t x / 2 := by
      have := (hψpos t x).ne'
      field_simp
    rw [e] at key'
    linarith
  intro ε hε
  -- only short lists can violate the bound
  obtain ⟨R, hR⟩ := exists_nat_gt (|C| / ε)
  have hlong : ∀ t ∈ Icc 0 T, ∀ x, R ≤ x.length → w t x - ε * ψ t x < 0 := by
    intro t ht x hx
    have h1 := hC t ht x
    have h2 := hψge t ht.1 x
    have hxR : (R : ℝ) ≤ x.length := by exact_mod_cast hx
    have hl : |C| / ε < 1 + x.length := by linarith
    have hl' : |C| < ε * (1 + x.length) := by rwa [div_lt_iff₀ hε, mul_comm] at hl
    have hC' : C ≤ |C| := le_abs_self C
    have hpos : (0 : ℝ) < 1 + x.length := by positivity
    have : C * (1 + x.length) < ε * (1 + x.length) * (1 + x.length) :=
      mul_lt_mul_of_pos_right (by linarith) hpos
    nlinarith
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, x₁, hx₁⟩ := hcon
  -- the first time some short list reaches the bound
  let B : Set ℝ := {t | t ∈ Icc 0 T ∧ ∃ x ∈ shortLists R, 0 ≤ w t x - ε * ψ t x}
  have hcont : ∀ x, ContinuousOn (fun s => w s x - ε * ψ s x) (Icc 0 T) := fun x s hs =>
    (((hd x s hs).continuousWithinAt.mono Icc_subset_Ici_self).sub
      ((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).continuousWithinAt))
  have hBclosed : IsClosed B := by
    have : B = ⋃ x ∈ shortLists R, (Icc 0 T ∩ {t | 0 ≤ w t x - ε * ψ t x}) := by
      ext t
      simp only [B, mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
      constructor
      · rintro ⟨ht, x, hx, h⟩
        exact ⟨x, hx, ht, h⟩
      · rintro ⟨x, hx, ht, h⟩
        exact ⟨ht, x, hx, h⟩
    rw [this]
    exact isClosed_biUnion_finset fun x _ =>
      (hcont x).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hx₁R : x₁ ∈ shortLists R := by
    rw [mem_shortLists]
    by_contra h
    push Not at h
    exact absurd (hlong t₁ ht₁ x₁ h) (by linarith)
  have hBne : B.Nonempty := ⟨t₁, ht₁, x₁, hx₁R, by linarith⟩
  have hBbdd : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
  set τ := sInf B with hτdef
  have hτB : τ ∈ B := hBclosed.csInf_mem hBne hBbdd
  obtain ⟨hτI, x₀, hx₀, hx₀v⟩ := hτB
  have hbefore : ∀ t, 0 ≤ t → t < τ → ∀ x, w t x - ε * ψ t x < 0 := by
    intro t ht htτ x
    have htI : t ∈ Icc 0 T := ⟨ht, htτ.le.trans hτI.2⟩
    by_cases hx : x ∈ shortLists R
    · by_contra hge
      push Not at hge
      exact absurd (csInf_le hBbdd ⟨htI, x, hx, hge⟩) (not_le.mpr htτ)
    · rw [mem_shortLists, not_lt] at hx
      exact hlong t htI x hx
  have hτpos : 0 < τ := by
    rcases hτI.1.eq_or_lt with h | h
    · exfalso
      have := h0 x₀
      have := hψpos 0 x₀
      rw [← h] at hx₀v
      nlinarith
    · exact h
  -- at time `τ`, every list is below the bound, with equality at `x₀`
  have hat : ∀ x, w τ x - ε * ψ τ x ≤ 0 := by
    intro x
    have hτI' : τ ∈ Icc 0 T := hτI
    have hcw : ContinuousWithinAt (fun s => w s x - ε * ψ s x) (Ico 0 τ) τ :=
      ((hcont x) τ hτI').mono fun s hs => ⟨hs.1, hs.2.le.trans hτI.2⟩
    have hmem : τ ∈ closure (Ico 0 τ) := by
      rw [closure_Ico hτpos.ne]
      exact ⟨hτpos.le, le_rfl⟩
    exact ContinuousWithinAt.closure_le (f := fun s => w s x - ε * ψ s x)
      (g := fun _ => (0 : ℝ)) hmem hcw continuousWithinAt_const
      (fun s hs => (hbefore s hs.1 hs.2 x).le)
  have hx₀eq : w τ x₀ - ε * ψ τ x₀ = 0 := le_antisymm (hat x₀) hx₀v
  -- the derivative at `τ` is nonnegative, as `τ` is a maximum on `[0, τ]`
  have hψd : HasDerivAt (fun s => ψ s x₀) (κ * ψ τ x₀) τ := by
    have h := ((hasDerivAt_id τ).const_mul κ).exp.mul_const ((1 + (x₀.length : ℝ)) ^ 2)
    exact h.congr_deriv (by simp only [ψ, id]; ring)
  have hvd : HasDerivAt (fun s => w s x₀ - ε * ψ s x₀) (w' τ x₀ - ε * (κ * ψ τ x₀)) τ :=
    ((hd x₀ τ hτI).hasDerivAt (Ici_mem_nhds hτpos)).sub (hψd.const_mul ε)
  have hmin : IsMinOn (fun s => -(w s x₀ - ε * ψ s x₀)) (Icc 0 τ) τ := by
    intro s hs
    simp only [mem_ofPred_eq]
    rcases hs.2.lt_or_eq with h | h
    · have := hbefore s hs.1 h x₀
      linarith
    · rw [h]
  have hfoc := MathlibExt.Analysis.Calculus.IntervalMinimizer.mul_sub_nonneg_of_isMinOn_Icc
    (⟨hτpos.le, le_rfl⟩ : τ ∈ Icc 0 τ) hmin hvd.neg (⟨le_rfl, hτpos.le⟩ : (0 : ℝ) ∈ Icc 0 τ)
  have hder : 0 ≤ w' τ x₀ - ε * (κ * ψ τ x₀) := by nlinarith
  -- but the subsolution inequality makes it negative
  have hgen : generator ν lam μ π (fun z => w τ z - ε * ψ τ z) x₀ ≤ 0 :=
    generator_nonpos_of_le hν hlam hμ hπ fun z => by rw [hx₀eq]; exact hat z
  rw [generator_sub_mul] at hgen
  have hψgen : generator ν lam μ π (ψ τ) x₀ ≤ 3 * lam * ψ τ x₀ := by
    have h := generator_sq_le (ν := ν) hlam hμ hπ1 x₀
    have e : ψ τ = fun z => Real.exp (κ * τ) * (1 + (z.length : ℝ)) ^ 2 := rfl
    have e2 : generator ν lam μ π (fun z => Real.exp (κ * τ) * (1 + (z.length : ℝ)) ^ 2) x₀ =
        Real.exp (κ * τ) * generator ν lam μ π (fun z => (1 + (z.length : ℝ)) ^ 2) x₀ := by
      have := generator_sub_mul (ν := ν) (lam := lam) (μ := μ) (π := π) (fun _ => 0)
        (fun z => (1 + (z.length : ℝ)) ^ 2) (-Real.exp (κ * τ)) x₀
      have h0' : generator ν lam μ π (fun _ => (0 : ℝ)) x₀ = 0 := by simp [generator]
      simp only [zero_sub, neg_mul, neg_neg, h0'] at this
      simpa using this
    rw [e, e2]
    have := Real.exp_pos (κ * τ)
    nlinarith
  have hsub' := hsub x₀ τ hτI
  have := hψpos τ x₀
  nlinarith

end Comparison

/-! ### The time functions -/

section Time

variable {ν lam μ : ℝ}

private theorem gamma_pos (hlam : 0 < lam) (hlamμ : lam < μ) : 0 < gamma lam μ :=
  div_pos hlam (hlam.trans hlamμ)

private theorem gamma_lt_one (hlam : 0 < lam) (hlamμ : lam < μ) : gamma lam μ < 1 := by
  rw [gamma, div_lt_one (hlam.trans hlamμ)]
  exact hlamμ

private theorem exp_le_one_of_nonneg (hlamμ : lam < μ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((lam - μ) * t) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)

private theorem one_sub_gamma_mul_exp_pos (hlam : 0 < lam) (hlamμ : lam < μ) {t : ℝ}
    (ht : 0 ≤ t) : 0 < 1 - gamma lam μ * Real.exp ((lam - μ) * t) := by
  have h1 := exp_le_one_of_nonneg hlamμ ht
  have h2 := gamma_lt_one hlam hlamμ
  have h3 := gamma_pos hlam hlamμ
  have h4 := Real.exp_pos ((lam - μ) * t)
  nlinarith

private theorem eta_nonneg (hlam : 0 < lam) (hlamμ : lam < μ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ eta lam μ t :=
  div_nonneg (by linarith [exp_le_one_of_nonneg hlamμ ht])
    (one_sub_gamma_mul_exp_pos hlam hlamμ ht).le

/-- `1 - η(t) = (1 - γ) e^{(λ - μ) t} / (1 - γ e^{(λ - μ) t})`. -/
private theorem one_sub_eta (hlam : 0 < lam) (hlamμ : lam < μ) {t : ℝ} (ht : 0 ≤ t) :
    1 - eta lam μ t = (1 - gamma lam μ) * Real.exp ((lam - μ) * t) /
      (1 - gamma lam μ * Real.exp ((lam - μ) * t)) := by
  have := (one_sub_gamma_mul_exp_pos hlam hlamμ ht).ne'
  rw [eta, eq_div_iff this, sub_mul, div_mul_cancel₀ _ this]
  ring

private theorem one_sub_eta_pos (hlam : 0 < lam) (hlamμ : lam < μ) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 - eta lam μ t := by
  rw [one_sub_eta hlam hlamμ ht]
  exact div_pos (mul_pos (by linarith [gamma_lt_one hlam hlamμ]) (Real.exp_pos _))
    (one_sub_gamma_mul_exp_pos hlam hlamμ ht)

private theorem eta_lt_one (hlam : 0 < lam) (hlamμ : lam < μ) {t : ℝ} (ht : 0 ≤ t) :
    eta lam μ t < 1 := by
  linarith [one_sub_eta_pos hlam hlamμ ht]

/-- A lower bound for `1 - η(t)` uniform on `[0, T]`. -/
private theorem one_sub_eta_ge (hlam : 0 < lam) (hlamμ : lam < μ) {t T : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) :
    (1 - gamma lam μ) * Real.exp ((lam - μ) * T) ≤ 1 - eta lam μ t := by
  rw [one_sub_eta hlam hlamμ ht, le_div_iff₀ (one_sub_gamma_mul_exp_pos hlam hlamμ ht)]
  have h1 : Real.exp ((lam - μ) * T) ≤ Real.exp ((lam - μ) * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 := gamma_pos hlam hlamμ
  have h3 := gamma_lt_one hlam hlamμ
  have h4 := Real.exp_pos ((lam - μ) * t)
  have h5 := Real.exp_pos ((lam - μ) * T)
  have h6 : 0 < (1 - gamma lam μ) * Real.exp ((lam - μ) * T) := mul_pos (by linarith) h5
  have h7 : (1 - gamma lam μ) * Real.exp ((lam - μ) * T) *
      (1 - gamma lam μ * Real.exp ((lam - μ) * t)) ≤
      (1 - gamma lam μ) * Real.exp ((lam - μ) * T) :=
    mul_le_of_le_one_right h6.le (by nlinarith [mul_pos h2 h4])
  have h8 : (1 - gamma lam μ) * Real.exp ((lam - μ) * T) ≤
      (1 - gamma lam μ) * Real.exp ((lam - μ) * t) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

private theorem one_sub_gamma_mul_eta_pos (hlam : 0 < lam) (hlamμ : lam < μ) {t : ℝ}
    (ht : 0 ≤ t) : 0 < 1 - gamma lam μ * eta lam μ t := by
  have h1 := eta_lt_one hlam hlamμ ht
  have h2 := eta_nonneg hlam hlamμ ht
  have h3 := gamma_lt_one hlam hlamμ
  have h4 := gamma_pos hlam hlamμ
  nlinarith

private theorem gamma_mul (hlam : 0 < lam) (hlamμ : lam < μ) : gamma lam μ * μ = lam := by
  rw [gamma, div_mul_cancel₀ _ (hlam.trans hlamμ).ne']

/-- `η' = (1 - η)(μ - λ η)`, the Riccati equation behind the first-nucleotide formula. -/
private theorem hasDerivAt_eta (hlam : 0 < lam) (hlamμ : lam < μ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (eta lam μ) ((1 - eta lam μ t) * (μ - lam * eta lam μ t)) t := by
  have hμ : 0 < μ := hlam.trans hlamμ
  set E := Real.exp ((lam - μ) * t) with hE
  have hden : 0 < 1 - gamma lam μ * E := one_sub_gamma_mul_exp_pos hlam hlamμ ht
  have hEd : HasDerivAt (fun s => Real.exp ((lam - μ) * s)) ((lam - μ) * E) t := by
    have h := ((hasDerivAt_id t).const_mul (lam - μ)).exp
    exact h.congr_deriv (by simp only [id, mul_one, hE]; ring)
  have h1 : HasDerivAt (fun s => 1 - Real.exp ((lam - μ) * s)) (-((lam - μ) * E)) t := by
    simpa using hEd.const_sub 1
  have h2 : HasDerivAt (fun s => 1 - gamma lam μ * Real.exp ((lam - μ) * s))
      (-(gamma lam μ * ((lam - μ) * E))) t := by
    simpa using (hEd.const_mul (gamma lam μ)).const_sub 1
  have h := HasDerivAt.div h1 h2 hden.ne'
  refine h.congr_deriv ?_
  have hne : 0 < μ - lam * E := by
    have h' := mul_pos hμ hden
    rw [mul_sub, mul_one, gamma, ← mul_assoc, mul_div_cancel₀ _ hμ.ne'] at h'
    linarith
  simp only [eta, gamma] at *
  rw [← hE]
  have hne' : μ - lam * E ≠ 0 := hne.ne'
  have hμ' : μ ≠ 0 := hμ.ne'
  field_simp
  ring

/-- `ψ' = -ψ (ν + μ + λ (1 - η))`. -/
private theorem hasDerivAt_psi (hlam : 0 < lam) (hlamμ : lam < μ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (psi ν lam μ) (-(psi ν lam μ t) * (ν + μ + lam * (1 - eta lam μ t))) t := by
  have h := (((hasDerivAt_eta hlam hlamμ ht).const_mul (gamma lam μ)).const_sub 1).mul
    (((hasDerivAt_id t).const_mul (-(μ + ν))).exp)
  refine h.congr_deriv ?_
  simp only [psi, id, mul_one]
  have e : gamma lam μ * ((1 - eta lam μ t) * (μ - lam * eta lam μ t)) =
      lam * (1 - eta lam μ t) * (1 - gamma lam μ * eta lam μ t) := by
    have hμ : μ ≠ 0 := (hlam.trans hlamμ).ne'
    simp only [gamma]
    field_simp
  linear_combination (-Real.exp (-(μ + ν) * t)) * e

/-- `φ = (1 - γ η) - ψ / (1 - η)`. -/
private theorem phi_eq (hlam : 0 < lam) (hlamμ : lam < μ) {t : ℝ} (ht : 0 ≤ t) :
    phi ν lam μ t = (1 - gamma lam μ * eta lam μ t) - psi ν lam μ t / (1 - eta lam μ t) := by
  have h := (one_sub_eta_pos hlam hlamμ ht).ne'
  have he : Real.exp (-μ * t) * Real.exp (-ν * t) = Real.exp (-(μ + ν) * t) := by
    rw [← Real.exp_add]
    ring_nf
  rw [phi, psi, eq_sub_iff_add_eq, ← add_div, div_eq_iff h, ← he]
  ring

/-- `φ' = -λ (1 - η)(1 - γ η) + ψ (ν + λ) / (1 - η)`, within `[0, ∞)`. -/
private theorem hasDerivWithinAt_phi (hlam : 0 < lam) (hlamμ : lam < μ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (phi ν lam μ) (-(lam * (1 - eta lam μ t) * (1 - gamma lam μ * eta lam μ t)) +
      psi ν lam μ t * (ν + lam) / (1 - eta lam μ t)) (Set.Ici 0) t := by
  have hη := hasDerivAt_eta hlam hlamμ ht
  have hψ := hasDerivAt_psi (ν := ν) hlam hlamμ ht
  have hpos := one_sub_eta_pos hlam hlamμ ht
  have h := ((hη.const_mul (gamma lam μ)).const_sub 1).sub (hψ.div (hη.const_sub 1) hpos.ne')
  refine (h.hasDerivWithinAt.congr (fun s hs => phi_eq hlam hlamμ hs)
    (phi_eq hlam hlamμ ht)).congr_deriv ?_
  have e : gamma lam μ * ((1 - eta lam μ t) * (μ - lam * eta lam μ t)) =
      lam * (1 - eta lam μ t) * (1 - gamma lam μ * eta lam μ t) := by
    have hμ : μ ≠ 0 := (hlam.trans hlamμ).ne'
    simp only [gamma]
    field_simp
  rw [e]
  have h1 : (-psi ν lam μ t * (ν + μ + lam * (1 - eta lam μ t)) * (1 - eta lam μ t) -
      psi ν lam μ t * -((1 - eta lam μ t) * (μ - lam * eta lam μ t))) /
      (1 - eta lam μ t) ^ 2 = -(psi ν lam μ t * (ν + lam) / (1 - eta lam μ t)) := by
    field_simp
    ring
  rw [h1]
  ring

private theorem hasDerivAt_beta (t : ℝ) :
    HasDerivAt (beta lam μ) (-(μ - lam) * beta lam μ t) t := by
  have h := ((hasDerivAt_id t).const_mul (-(μ - lam))).exp
  exact h.congr_deriv (by simp only [beta, id, mul_one]; ring)

private theorem beta_pos (t : ℝ) : 0 < beta lam μ t := Real.exp_pos _

private theorem eta_zero : eta lam μ 0 = 0 := by
  simp [eta]

private theorem psi_zero : psi ν lam μ 0 = 1 := by
  simp [psi, eta_zero]

private theorem phi_zero : phi ν lam μ 0 = 0 := by
  simp [phi, eta_zero]

private theorem beta_zero : beta lam μ 0 = 1 := by simp [beta]

/-- `η` is strictly increasing on `[0, ∞)`. -/
private theorem eta_strictMonoOn (hlam : 0 < lam) (hlamμ : lam < μ) :
    StrictMonoOn (eta lam μ) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t ht => (hasDerivAt_eta hlam hlamμ ht).continuousAt.continuousWithinAt)
    (fun t ht => ?_)
  rw [interior_Ici] at ht
  rw [(hasDerivAt_eta hlam hlamμ (le_of_lt ht)).deriv]
  have h1 := one_sub_eta_pos hlam hlamμ (le_of_lt ht)
  have h2 := eta_lt_one hlam hlamμ (le_of_lt ht)
  have h3 : 0 < μ - lam * eta lam μ t := by nlinarith
  positivity

end Time

/-! ### The two formulas solve the backward equation -/

section Formulas

open Set

variable {ν lam μ : ℝ} {π : Fin 4 → ℝ}

private theorem hasDerivAt_siteSum (σ : Fin 4) (x : List (Fin 4)) (r : ℝ) :
    HasDerivAt (fun r => siteSum r σ x) (siteSumDeriv r σ x) r := by
  induction x with
  | nil => simpa [siteSum, siteSumDeriv] using hasDerivAt_const r (0 : ℝ)
  | cons a x ih =>
    simp only [siteSum, siteSumDeriv]
    have h := ((hasDerivAt_id r).mul ih).const_add (if a = σ then (1 : ℝ) else 0)
    exact h.congr_deriv (by simp only [id, one_mul])

private theorem siteSum_nonneg {r : ℝ} (hr : 0 ≤ r) (σ : Fin 4) (x : List (Fin 4)) :
    0 ≤ siteSum r σ x := by
  induction x with
  | nil => simp [siteSum]
  | cons a x ih =>
    simp only [siteSum]
    have : (0 : ℝ) ≤ if a = σ then 1 else 0 := by split_ifs <;> norm_num
    positivity

/-- `S(r, x) ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
private theorem siteSum_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (σ : Fin 4) (x : List (Fin 4)) :
    siteSum r σ x ≤ 1 / (1 - r) := by
  induction x with
  | nil => simp only [siteSum]; exact div_nonneg zero_le_one (by linarith)
  | cons a x ih =>
    simp only [siteSum]
    have h1 : (if a = σ then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have h2 : r * siteSum r σ x ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left ih hr
    have e : 1 + r * (1 / (1 - r)) = 1 / (1 - r) := by
      field_simp [(by linarith : (1 : ℝ) - r ≠ 0)]
      ring
    linarith

/-- The claimed expected length `|x| β(t) + γ (1 - β(t)) / (1 - γ)`. -/
private noncomputable def lengthFormula (lam μ t : ℝ) (x : List (Fin 4)) : ℝ :=
  (x.length : ℝ) * beta lam μ t + gamma lam μ * (1 - beta lam μ t) / (1 - gamma lam μ)

/-- The claimed first-nucleotide probability. -/
private noncomputable def headFormula (ν lam μ : ℝ) (π : Fin 4 → ℝ) (σ : Fin 4) (t : ℝ)
    (x : List (Fin 4)) : ℝ :=
  π σ * phi ν lam μ t * (1 - eta lam μ t ^ x.length) +
    psi ν lam μ t * siteSum (eta lam μ t) σ x + π σ * gamma lam μ * eta lam μ t

private theorem generator_lengthFormula (hπ1 : ∑ σ, π σ = 1) (t : ℝ) (x : List (Fin 4)) :
    generator ν lam μ π (lengthFormula lam μ t) x =
      beta lam μ t * (lam * ((x.length : ℝ) + 1) - μ * x.length) := by
  have e : lengthFormula lam μ t = fun z => (fun z => beta lam μ t * (z.length : ℝ)) z +
      (fun _ => gamma lam μ * (1 - beta lam μ t) / (1 - gamma lam μ)) z :=
    funext fun z => by simp only [lengthFormula]; ring
  rw [e, generator_add, generator_const_mul, generator_const, generator_length hπ1]
  ring

/-- The expected-length formula solves the backward equation. -/
private theorem hasDerivAt_lengthFormula (hlam : 0 < lam) (hlamμ : lam < μ)
    (hπ1 : ∑ σ, π σ = 1) (t : ℝ) (x : List (Fin 4)) :
    HasDerivAt (fun s => lengthFormula lam μ s x)
      (generator ν lam μ π (lengthFormula lam μ t) x) t := by
  rw [generator_lengthFormula hπ1]
  have hb := hasDerivAt_beta (lam := lam) (μ := μ) t
  have h := (hb.const_mul (x.length : ℝ)).add
    (((hb.const_sub 1).const_mul (gamma lam μ)).div_const (1 - gamma lam μ))
  refine h.congr_deriv ?_
  have hμ : μ ≠ 0 := (hlam.trans hlamμ).ne'
  have hμl : μ - lam ≠ 0 := by linarith
  have key : gamma lam μ * (μ - lam) / (1 - gamma lam μ) = lam := by
    simp only [gamma]
    field_simp
  rw [show gamma lam μ * -(-(μ - lam) * beta lam μ t) / (1 - gamma lam μ) =
    beta lam μ t * (gamma lam μ * (μ - lam) / (1 - gamma lam μ)) by ring, key]
  ring

private theorem generator_headFormula (hπ1 : ∑ σ, π σ = 1) (σ : Fin 4) (t : ℝ)
    (x : List (Fin 4)) :
    generator ν lam μ π (headFormula ν lam μ π σ t) x =
      π σ * phi ν lam μ t * -(μ * x.length * (eta lam μ t ^ (x.length - 1) -
          eta lam μ t ^ x.length) +
        lam * ((x.length : ℝ) + 1) * (eta lam μ t ^ (x.length + 1) - eta lam μ t ^ x.length)) +
      psi ν lam μ t * (ν * (π σ * ∑ i ∈ Finset.range x.length, eta lam μ t ^ i -
          siteSum (eta lam μ t) σ x) +
        μ * ((1 - eta lam μ t) * siteSumDeriv (eta lam μ t) σ x - siteSum (eta lam μ t) σ x) +
        lam * (π σ * ∑ i ∈ Finset.range (x.length + 1), eta lam μ t ^ i -
          (1 - eta lam μ t) * (eta lam μ t * siteSumDeriv (eta lam μ t) σ x +
            siteSum (eta lam μ t) σ x))) := by
  set r := eta lam μ t
  have e : headFormula ν lam μ π σ t = fun z =>
      (fun z => (fun z => π σ * phi ν lam μ t * (fun z => 1 - r ^ z.length) z) z +
        (fun z => psi ν lam μ t * siteSum r σ z) z) z +
      (fun _ => π σ * gamma lam μ * r) z :=
    funext fun z => by simp only [headFormula, r]
  have e2 : (fun z : List (Fin 4) => 1 - r ^ z.length) =
      fun z => (fun _ => (1 : ℝ)) z - 1 * (fun z => r ^ z.length) z :=
    funext fun z => by ring
  rw [e, generator_add, generator_add, generator_const_mul, generator_const_mul, generator_const,
    e2, generator_sub_mul, generator_const, generator_pow_length hπ1, generator_siteSum hπ1]
  ring

/-- The algebraic identity behind the backward equation for the first-nucleotide formula. -/
private theorem head_identity (πσ φ ψ r S S' lam μ ν γ : ℝ) (n : ℕ) (hr : r ≠ 1)
    (hγ : γ * μ = lam) (hφ : φ = (1 - γ * r) - ψ / (1 - r)) :
    πσ * ((-(lam * (1 - r) * (1 - γ * r)) + ψ * (ν + lam) / (1 - r)) * (1 - r ^ n) -
        φ * (n * r ^ (n - 1) * ((1 - r) * (μ - lam * r)))) +
      ((-ψ * (ν + μ + lam * (1 - r))) * S + ψ * (S' * ((1 - r) * (μ - lam * r)))) +
      πσ * γ * ((1 - r) * (μ - lam * r)) =
    πσ * φ * -(μ * n * (r ^ (n - 1) - r ^ n) + lam * ((n : ℝ) + 1) * (r ^ (n + 1) - r ^ n)) +
      ψ * (ν * (πσ * ((r ^ n - 1) / (r - 1)) - S) + μ * ((1 - r) * S' - S) +
        lam * (πσ * ((r ^ (n + 1) - 1) / (r - 1)) - (1 - r) * (r * S' + S))) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  subst hφ
  rw [← hγ]
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_mul, pow_zero, zero_tsub, zero_add, pow_one]
    field_simp
    ring
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    ring

/-- The first-nucleotide formula solves the backward equation within `[0, ∞)`. -/
private theorem hasDerivWithinAt_headFormula (hlam : 0 < lam) (hlamμ : lam < μ)
    (hπ1 : ∑ σ, π σ = 1) (σ : Fin 4) {t : ℝ} (ht : 0 ≤ t) (x : List (Fin 4)) :
    HasDerivWithinAt (fun s => headFormula ν lam μ π σ s x)
      (generator ν lam μ π (headFormula ν lam μ π σ t) x) (Ici 0) t := by
  rw [generator_headFormula hπ1]
  have hη := hasDerivAt_eta hlam hlamμ ht
  have hψ := hasDerivAt_psi (ν := ν) hlam hlamμ ht
  have hφ := hasDerivWithinAt_phi (ν := ν) hlam hlamμ ht
  have hS := (hasDerivAt_siteSum σ x (eta lam μ t)).comp t hη
  have h := (((hφ.const_mul (π σ)).mul ((hη.pow x.length).const_sub 1).hasDerivWithinAt).add
      (hψ.mul hS).hasDerivWithinAt).add (hη.const_mul (π σ * gamma lam μ)).hasDerivWithinAt
  refine h.congr_deriv ?_
  have hr1 : eta lam μ t ≠ 1 := (eta_lt_one hlam hlamμ ht).ne
  simp only [Pi.pow_apply, Function.comp_apply]
  rw [geom_sum_eq hr1, geom_sum_eq hr1]
  have key := head_identity (π σ) (phi ν lam μ t) (psi ν lam μ t) (eta lam μ t)
    (siteSum (eta lam μ t) σ x) (siteSumDeriv (eta lam μ t) σ x) lam μ ν (gamma lam μ) x.length
    hr1 (gamma_mul hlam hlamμ) (phi_eq hlam hlamμ ht)
  linear_combination key

private theorem lengthFormula_zero (x : List (Fin 4)) : lengthFormula lam μ 0 x = x.length := by
  simp [lengthFormula, beta_zero]

private theorem headFormula_zero (σ : Fin 4) (x : List (Fin 4)) :
    headFormula ν lam μ π σ 0 x = if x.head? = some σ then 1 else 0 := by
  simp only [headFormula, phi_zero, eta_zero, psi_zero, mul_zero, zero_mul, zero_add, add_zero,
    one_mul]
  cases x with
  | nil => simp [siteSum]
  | cons a x => simp [siteSum]

/-- The expected-length formula is bounded by `(1 + γ / (1 - γ)) (1 + |x|)` at `t ≥ 0`. -/
private theorem abs_lengthFormula_le (hlam : 0 < lam) (hlamμ : lam < μ) {t : ℝ} (ht : 0 ≤ t)
    (x : List (Fin 4)) :
    |lengthFormula lam μ t x| ≤ (1 + gamma lam μ / (1 - gamma lam μ)) * (1 + x.length) := by
  have hγ0 := gamma_pos hlam hlamμ
  have hγ1 := gamma_lt_one hlam hlamμ
  have hb0 := beta_pos (lam := lam) (μ := μ) t
  have hb1 : beta lam μ t ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hc : 0 ≤ gamma lam μ / (1 - gamma lam μ) := div_nonneg hγ0.le (by linarith)
  have hn : (0 : ℝ) ≤ x.length := Nat.cast_nonneg _
  have e : gamma lam μ * (1 - beta lam μ t) / (1 - gamma lam μ) =
      (1 - beta lam μ t) * (gamma lam μ / (1 - gamma lam μ)) := by ring
  have h0 : 0 ≤ lengthFormula lam μ t x := by
    simp only [lengthFormula, e]
    have := mul_nonneg (sub_nonneg.mpr hb1) hc
    positivity
  rw [abs_of_nonneg h0]
  simp only [lengthFormula, e]
  have h1 : (x.length : ℝ) * beta lam μ t ≤ x.length := mul_le_of_le_one_right hn hb1
  have h2 : (1 - beta lam μ t) * (gamma lam μ / (1 - gamma lam μ)) ≤
      gamma lam μ / (1 - gamma lam μ) := mul_le_of_le_one_left hc (by linarith)
  nlinarith

/-- The first-nucleotide formula is bounded uniformly on `[0, T]`. -/
private theorem abs_headFormula_le (hν : 0 < ν) (hlam : 0 < lam) (hlamμ : lam < μ)
    (hπ : ∀ σ, 0 ≤ π σ) (hπ1 : ∑ σ, π σ = 1) (σ : Fin 4) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (x : List (Fin 4)) :
    |headFormula ν lam μ π σ t x| ≤
      (2 + 2 / ((1 - gamma lam μ) * Real.exp ((lam - μ) * T))) * (1 + x.length) := by
  set B := 1 / ((1 - gamma lam μ) * Real.exp ((lam - μ) * T)) with hB
  have hγ0 := gamma_pos hlam hlamμ
  have hγ1 := gamma_lt_one hlam hlamμ
  have hD : 0 < (1 - gamma lam μ) * Real.exp ((lam - μ) * T) :=
    mul_pos (by linarith) (Real.exp_pos _)
  have hB0 : 0 < B := by positivity
  have hη0 := eta_nonneg hlam hlamμ ht
  have hη1 := eta_lt_one hlam hlamμ ht
  have h1η := one_sub_eta_ge hlam hlamμ ht htT
  have h1ηp := one_sub_eta_pos hlam hlamμ ht
  have hinv : 1 / (1 - eta lam μ t) ≤ B := by
    rw [hB]
    exact one_div_le_one_div_of_le hD h1η
  have hπσ : π σ ≤ 1 := hπ1 ▸ Finset.single_le_sum (fun τ _ => hπ τ) (Finset.mem_univ σ)
  have hπσ0 := hπ σ
  have hγη : 0 ≤ gamma lam μ * eta lam μ t := mul_nonneg hγ0.le hη0
  have hγη1 : gamma lam μ * eta lam μ t ≤ 1 := by nlinarith
  have hψ0 : 0 ≤ psi ν lam μ t :=
    mul_nonneg (by linarith [one_sub_gamma_mul_eta_pos hlam hlamμ ht]) (Real.exp_pos _).le
  have hψ1 : psi ν lam μ t ≤ 1 := by
    have he : Real.exp (-(μ + ν) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have := Real.exp_pos (-(μ + ν) * t)
    simp only [psi]
    nlinarith
  have hS0 := siteSum_nonneg hη0 σ x
  have hS1 := (siteSum_le hη0 hη1 σ x).trans hinv
  have hpow0 : 0 ≤ eta lam μ t ^ x.length := pow_nonneg hη0 _
  have hpow1 : eta lam μ t ^ x.length ≤ 1 := pow_le_one₀ hη0 hη1.le
  have hφ : |phi ν lam μ t| ≤ 1 + B := by
    rw [phi_eq hlam hlamμ ht]
    have h2 : psi ν lam μ t / (1 - eta lam μ t) ≤ B := by
      rw [div_eq_mul_one_div]
      calc psi ν lam μ t * (1 / (1 - eta lam μ t)) ≤ 1 * B :=
            mul_le_mul hψ1 hinv (by positivity) zero_le_one
        _ = B := one_mul B
    have h3 : 0 ≤ psi ν lam μ t / (1 - eta lam μ t) := div_nonneg hψ0 h1ηp.le
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have hT1 : |π σ * phi ν lam μ t * (1 - eta lam μ t ^ x.length)| ≤ 1 + B := by
    rw [abs_mul, abs_mul, abs_of_nonneg hπσ0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - _)]
    calc π σ * |phi ν lam μ t| * (1 - eta lam μ t ^ x.length) ≤ 1 * (1 + B) * 1 := by
          gcongr
          linarith
      _ = 1 + B := by ring
  have hT2 : |psi ν lam μ t * siteSum (eta lam μ t) σ x| ≤ B := by
    rw [abs_of_nonneg (mul_nonneg hψ0 hS0)]
    calc psi ν lam μ t * siteSum (eta lam μ t) σ x ≤ 1 * B := mul_le_mul hψ1 hS1 hS0 zero_le_one
      _ = B := one_mul B
  have hT3 : |π σ * gamma lam μ * eta lam μ t| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    calc π σ * gamma lam μ * eta lam μ t ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hT1 hT2))
    hT3)
  have hx : (1 : ℝ) ≤ 1 + x.length := by simp
  have hpos : 0 ≤ 2 + 2 * B := by positivity
  have e : (2 : ℝ) / ((1 - gamma lam μ) * Real.exp ((lam - μ) * T)) = 2 * B := by
    rw [hB]; ring
  rw [e]
  simp only [headFormula]
  nlinarith

end Formulas

/-! ### Expectations from the backward equation -/

section Sandwich

open Set Filter

variable {ν lam μ : ℝ} {π : Fin 4 → ℝ}

private theorem toReal_le_one (p : PMF (List (Fin 4))) (y : List (Fin 4)) : (p y).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one y)

/-- **Expectations solving the backward equation.** Let `f ≥ 0` grow at most linearly in the
length, and let `G` solve the backward equation within `[0, ∞)`, with `G 0 = f` and with
linear growth in the length on every `[0, T]`. Then `∑_y f y P(t, x, y) = G t x`. The proof
compares the finite truncations `∑_{|y| ≤ K} f y P(t, x, y)`, which solve the backward equation,
with `G` from both sides. -/
private theorem hasSum_of_backward (hν : 0 ≤ ν) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hπ : ∀ σ, 0 ≤ π σ) (hπ1 : ∑ σ, π σ = 1) {P : ℝ → List (Fin 4) → PMF (List (Fin 4))}
    (hP : IsTKF91 P ν lam μ π) {f : List (Fin 4) → ℝ} (hf0 : ∀ y, 0 ≤ f y) {A : ℝ}
    (hfA : ∀ y, f y ≤ A * (1 + y.length)) {G : ℝ → List (Fin 4) → ℝ} (hG0 : ∀ x, G 0 x = f x)
    (hGd : ∀ x, ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun s => G s x) (generator ν lam μ π (G t) x) (Ici 0) t)
    (hGb : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, ∀ x, |G t x| ≤ C * (1 + x.length))
    {t : ℝ} (ht : 0 ≤ t) (x : List (Fin 4)) :
    HasSum (fun y => f y * (P t x y).toReal) (G t x) := by
  classical
  have hA : 0 ≤ A := by simpa using (hf0 []).trans (hfA [])
  obtain ⟨C, hC⟩ := hGb t
  -- the truncations
  let F : ℕ → ℝ → List (Fin 4) → ℝ := fun K s z =>
    ∑ y ∈ shortLists (K + 1), f y * (P s z y).toReal
  have hFnn : ∀ K s z, 0 ≤ F K s z := fun K s z =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hf0 y) ENNReal.toReal_nonneg
  have hFle : ∀ K s z, F K s z ≤ ∑ y ∈ shortLists (K + 1), f y := fun K s z =>
    Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hf0 y) (toReal_le_one _ y)
  have hF0 : ∀ K z, F K 0 z = if z ∈ shortLists (K + 1) then f z else 0 := by
    intro K z
    simp only [F, hP.initial, PMF.pure_apply]
    simp only [apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq']
  have hFd : ∀ K z, ∀ s, 0 ≤ s → HasDerivWithinAt (fun u => F K u z)
      (generator ν lam μ π (F K s) z) (Ici 0) s := by
    intro K z s hs
    have h := HasDerivWithinAt.fun_sum (u := shortLists (K + 1)) fun y _ =>
      (hP.backward z y s hs).const_mul (f y)
    refine h.congr_deriv ?_
    simp only [F]
    rw [generator_finset_sum]
    exact Finset.sum_congr rfl fun y _ => (generator_const_mul _ _ _).symm
  -- the truncations stay below `G`
  have hbelow : ∀ K, F K t x ≤ G t x := by
    intro K
    have hcp := nonpos_of_subsolution hν hlam hμ hπ hπ1 (T := t)
      (w := fun s z => F K s z - G s z)
      (w' := fun s z => generator ν lam μ π (F K s) z - generator ν lam μ π (G s) z)
      (fun z s hs => (hFd K z s hs.1).sub (hGd z s hs.1))
      (fun z s _ => by
        have := generator_sub_mul (ν := ν) (lam := lam) (μ := μ) (π := π) (F K s) (G s) 1 z
        simp only [one_mul] at this
        rw [this])
      (fun z => by
        rw [hF0, hG0]
        split_ifs <;> linarith [hf0 z])
      ((∑ y ∈ shortLists (K + 1), f y) + C) (fun s hs z => by
        have h1 := hFle K s z
        have h3 := hC s hs z
        have h4 := neg_abs_le (G s z)
        have hpos : (1 : ℝ) ≤ 1 + z.length := by simp
        have hS : 0 ≤ ∑ y ∈ shortLists (K + 1), f y := Finset.sum_nonneg fun y _ => hf0 y
        nlinarith)
    have := hcp t ⟨ht, le_rfl⟩ x
    linarith
  -- and above `G` up to `A e^{3λt} (1 + |x|)² / (K + 1)`
  let H : ℝ → List (Fin 4) → ℝ := fun s z => Real.exp (3 * lam * s) * (1 + (z.length : ℝ)) ^ 2
  have hHd : ∀ z s, HasDerivAt (fun u => H u z) (3 * lam * H s z) s := fun z s => by
    have h := ((hasDerivAt_id s).const_mul (3 * lam)).exp.mul_const ((1 + (z.length : ℝ)) ^ 2)
    exact h.congr_deriv (by simp only [id, mul_one]; ring)
  have hHgen : ∀ s z, generator ν lam μ π (H s) z ≤ 3 * lam * H s z := by
    intro s z
    have e : H s = fun z => Real.exp (3 * lam * s) * (1 + (z.length : ℝ)) ^ 2 := rfl
    rw [e, generator_const_mul]
    have := generator_sq_le (ν := ν) hlam hμ hπ1 z
    have hexp := Real.exp_pos (3 * lam * s)
    nlinarith
  have habove : ∀ K : ℕ, G t x - F K t x ≤ A / (K + 1) * H t x := by
    intro K
    have hK : (0 : ℝ) < K + 1 := by positivity
    have hc : 0 ≤ A / (K + 1) := div_nonneg hA hK.le
    have hcp := nonpos_of_subsolution hν hlam hμ hπ hπ1 (T := t)
      (w := fun s z => G s z - F K s z - A / (K + 1) * H s z)
      (w' := fun s z => generator ν lam μ π (G s) z - generator ν lam μ π (F K s) z -
        A / (K + 1) * (3 * lam * H s z))
      (fun z s hs => ((hGd z s hs.1).sub (hFd K z s hs.1)).sub
        (((hHd z s).const_mul (A / (K + 1))).hasDerivWithinAt))
      (fun z s _ => by
        have e1 := generator_sub_mul (ν := ν) (lam := lam) (μ := μ) (π := π)
          (fun z => G s z - F K s z) (H s) (A / (K + 1)) z
        have e2 := generator_sub_mul (ν := ν) (lam := lam) (μ := μ) (π := π) (G s) (F K s) 1 z
        simp only [one_mul] at e2
        rw [e1, e2]
        have := mul_le_mul_of_nonneg_left (hHgen s z) hc
        linarith)
      (fun z => by
        rw [hF0, hG0]
        have hH0 : H 0 z = (1 + (z.length : ℝ)) ^ 2 := by simp [H]
        rw [hH0]
        split_ifs with hz
        · have := mul_nonneg hc (sq_nonneg (1 + (z.length : ℝ)))
          linarith
        · rw [mem_shortLists, not_lt] at hz
          have hzK : (K : ℝ) + 1 ≤ 1 + z.length := by
            have : ((K + 1 : ℕ) : ℝ) ≤ z.length := by exact_mod_cast hz
            push_cast at this
            linarith
          have h1 := hfA z
          have hz0 : (0 : ℝ) ≤ 1 + z.length := by positivity
          have h2 : A * (1 + z.length) ≤ A / (K + 1) * (1 + (z.length : ℝ)) ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hK]
            nlinarith [mul_nonneg hA hz0]
          linarith)
      C (fun s hs z => by
        have h1 := hFnn K s z
        have h2 : 0 ≤ A / (K + 1) * H s z := mul_nonneg hc (by positivity)
        have h3 := le_abs_self (G s z)
        have h4 := hC s hs z
        linarith)
    have := hcp t ⟨ht, le_rfl⟩ x
    linarith
  -- the sum
  have hterm : ∀ y, 0 ≤ f y * (P t x y).toReal := fun y =>
    mul_nonneg (hf0 y) ENNReal.toReal_nonneg
  have hsub : ∀ u : Finset (List (Fin 4)), ∃ K, u ⊆ shortLists (K + 1) := by
    intro u
    refine ⟨u.sup List.length, fun y hy => ?_⟩
    rw [mem_shortLists]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hy)
  have hpart : ∀ u : Finset (List (Fin 4)), ∑ y ∈ u, f y * (P t x y).toReal ≤ G t x := by
    intro u
    obtain ⟨K, hK⟩ := hsub u
    exact (Finset.sum_le_sum_of_subset_of_nonneg hK fun y _ _ => hterm y).trans (hbelow K)
  have hsum : Summable fun y => f y * (P t x y).toReal := summable_of_sum_le hterm hpart
  have hle : ∑' y, f y * (P t x y).toReal ≤ G t x := hsum.tsum_le_of_sum_le hpart
  have hge : G t x ≤ ∑' y, f y * (P t x y).toReal := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (A * H t x / ε)
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    have h1 := habove K
    have h2 : F K t x ≤ ∑' y, f y * (P t x y).toReal :=
      hsum.sum_le_tsum _ fun y _ => hterm y
    have h3 : A / (K + 1) * H t x ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hK1]
      rw [div_lt_iff₀ hε] at hK
      nlinarith
    linarith
  exact (le_antisymm hle hge) ▸ hsum.hasSum

end Sandwich

/-! ### The expected length and the first-nucleotide probability -/

section Laws

open Set

variable {ν lam μ : ℝ} {π : Fin 4 → ℝ} {P : ℝ → List (Fin 4) → PMF (List (Fin 4))}

private local instance : MeasurableSingletonClass (List (Fin 4)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private theorem hasSum_length (hν : 0 < ν) (hlam : 0 < lam) (hlamμ : lam < μ)
    (hπ : ∀ σ, 0 ≤ π σ) (hπ1 : ∑ σ, π σ = 1) (hP : IsTKF91 P ν lam μ π) {t : ℝ} (ht : 0 ≤ t)
    (x : List (Fin 4)) :
    HasSum (fun y : List (Fin 4) => (y.length : ℝ) * (P t x y).toReal)
      (lengthFormula lam μ t x) :=
  hasSum_of_backward hν.le hlam.le (hlam.trans hlamμ).le hπ hπ1 hP
    (f := fun y => (y.length : ℝ)) (fun y => Nat.cast_nonneg _) (A := 1) (fun y => by simp)
    (G := lengthFormula lam μ) (fun x => lengthFormula_zero x)
    (fun x s _ => (hasDerivAt_lengthFormula hlam hlamμ hπ1 s x).hasDerivWithinAt)
    (fun _ => ⟨_, fun s hs x => abs_lengthFormula_le hlam hlamμ hs.1 x⟩) ht x

private theorem hasSum_head (hν : 0 < ν) (hlam : 0 < lam) (hlamμ : lam < μ)
    (hπ : ∀ σ, 0 ≤ π σ) (hπ1 : ∑ σ, π σ = 1) (hP : IsTKF91 P ν lam μ π) (σ : Fin 4) {t : ℝ}
    (ht : 0 ≤ t) (x : List (Fin 4)) :
    HasSum (fun y : List (Fin 4) => (if y.head? = some σ then (1 : ℝ) else 0) * (P t x y).toReal)
      (headFormula ν lam μ π σ t x) :=
  hasSum_of_backward hν.le hlam.le (hlam.trans hlamμ).le hπ hπ1 hP
    (f := fun y => if y.head? = some σ then (1 : ℝ) else 0)
    (fun y => by split_ifs <;> norm_num) (A := 1)
    (fun y => by
      have : (0 : ℝ) ≤ y.length := Nat.cast_nonneg _
      split_ifs <;> linarith)
    (G := headFormula ν lam μ π σ) (fun x => headFormula_zero σ x)
    (fun x s hs => hasDerivWithinAt_headFormula hlam hlamμ hπ1 σ hs x)
    (fun _ => ⟨_, fun s hs x => abs_headFormula_le hν hlam hlamμ hπ hπ1 σ hs.1 hs.2 x⟩) ht x

private theorem integrable_length (hν : 0 < ν) (hlam : 0 < lam) (hlamμ : lam < μ)
    (hπ : ∀ σ, 0 ≤ π σ) (hπ1 : ∑ σ, π σ = 1) (hP : IsTKF91 P ν lam μ π) {t : ℝ} (ht : 0 ≤ t)
    (x : List (Fin 4)) :
    Integrable (fun y : List (Fin 4) => (y.length : ℝ)) (P t x).toMeasure := by
  have hs := (hasSum_length hν hlam hlamμ hπ hπ1 hP ht x).summable
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have e : ∀ a : List (Fin 4), ‖(a.length : ℝ)‖ₑ * (P t x).toMeasure {a} =
      ENNReal.ofReal ((a.length : ℝ) * (P t x a).toReal) := by
    intro a
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSpace.measurableSet_top),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      Real.eNorm_eq_ofReal (Nat.cast_nonneg _)]
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun a => by positivity) hs]
  exact ENNReal.ofReal_lt_top

private theorem expectedLength_eq (hν : 0 < ν) (hlam : 0 < lam) (hlamμ : lam < μ)
    (hπ : ∀ σ, 0 ≤ π σ) (hπ1 : ∑ σ, π σ = 1) (hP : IsTKF91 P ν lam μ π) {t : ℝ} (ht : 0 ≤ t)
    (x : List (Fin 4)) : expectedLength P t x = lengthFormula lam μ t x := by
  rw [expectedLength, PMF.integral_eq_tsum _ _ (integrable_length hν hlam hlamμ hπ hπ1 hP ht x)]
  simp only [smul_eq_mul]
  rw [← (hasSum_length hν hlam hlamμ hπ hπ1 hP ht x).tsum_eq]
  exact tsum_congr fun y => mul_comm _ _

private theorem firstNucleotideProb_eq (hν : 0 < ν) (hlam : 0 < lam) (hlamμ : lam < μ)
    (hπ : ∀ σ, 0 ≤ π σ) (hπ1 : ∑ σ, π σ = 1) (hP : IsTKF91 P ν lam μ π) {t : ℝ} (ht : 0 ≤ t)
    (x : List (Fin 4)) (σ : Fin 4) :
    firstNucleotideProb P t x σ = headFormula ν lam μ π σ t x := by
  rw [firstNucleotideProb, PMF.toMeasure_apply _ MeasurableSpace.measurableSet_top,
    ENNReal.tsum_toReal_eq fun y =>
      ne_top_of_le_ne_top (PMF.apply_ne_top _ y) (Set.indicator_le_self _ _ y),
    ← (hasSum_head hν hlam hlamμ hπ hπ1 hP σ ht x).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq]
  split_ifs <;> simp

end Laws

/-! ### The theorem -/

/-- **Constructive initial-state identifiability of TKF91.** With `ν > 0`, `0 < lam < μ`,
and a nonnegative normalized nucleotide law `π`, actual expected lengths identify the
initial length by the stated affine inverse. Actual first-nucleotide probabilities obey
Fan–Roch's explicit formula. At any `M` strictly increasing nonnegative sampling offsets
from `h ≥ 0`, these probabilities identify a root sequence of length `M`, with indicator
matrix recovered as `V⁻¹ * Ψ⁻¹ * H` from `H = Ψ * V * Y`.

The process hypothesis uses only its dynamics, not these desired formulas. Length
integrability is part of the conclusion. Frequencies may vanish. The time-zero formula
and the empty-sequence case extend the source's positive-time and nonempty-sequence
statements by the initial point mass and the unique empty sequence, respectively.

Source: W.-T. L. Fan and S. Roch, "Statistically consistent and computationally efficient
inference of ancestral DNA sequences in the TKF91 model under dense taxon sampling",
arXiv:1707.05711, Definition 1, Lemmas 1–2, Sections 2.3 and 3,
https://doi.org/10.48550/arXiv.1707.05711; published in Bulletin of Mathematical Biology
82 (2020), 21, https://doi.org/10.1007/s11538-020-00693-3. -/
theorem constructive_initial_state_identifiability
    (ν lam μ : ℝ) (π : Fin 4 → ℝ) (hν : 0 < ν) (hlam : 0 < lam) (hlamμ : lam < μ)
    (hπ_nonneg : ∀ σ, 0 ≤ π σ) (hπ_sum : ∑ σ, π σ = 1)
    (P : ℝ → List (Fin 4) → PMF (List (Fin 4))) (hP : IsTKF91 P ν lam μ π)
    (h : ℝ) (hh : 0 ≤ h) :
    (∀ (t : ℝ), 0 ≤ t → ∀ x : List (Fin 4),
      Integrable (fun y : List (Fin 4) => (y.length : ℝ)) (P t x).toMeasure ∧
      expectedLength P t x = (x.length : ℝ) * beta lam μ t +
        gamma lam μ * (1 - beta lam μ t) / (1 - gamma lam μ)) ∧
    Function.Injective (fun M : ℕ => expectedLength P h (List.replicate M 0)) ∧
    (∀ x : List (Fin 4),
      (beta lam μ h)⁻¹ * (expectedLength P h x -
        gamma lam μ * (1 - beta lam μ h) / (1 - gamma lam μ)) = (x.length : ℝ)) ∧
    (∀ (t : ℝ), 0 ≤ t → 0 < psi ν lam μ t) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ (x : List (Fin 4)) (σ : Fin 4),
      firstNucleotideProb P t x σ =
        π σ * phi ν lam μ t * (1 - eta lam μ t ^ x.length) +
        psi ν lam μ t * (∑ i : Fin x.length,
          (if x.get i = σ then 1 else 0) * eta lam μ t ^ i.val) +
        π σ * gamma lam μ * eta lam μ t) ∧
    (∀ (M : ℕ) (t : Fin M → ℝ), (∀ j, 0 ≤ t j) → StrictMono t →
      let Ψ := Matrix.diagonal (fun j => psi ν lam μ (h + t j))
      let V := Matrix.vandermonde (fun j => eta lam μ (h + t j))
      Function.Injective (fun x : Fin M → Fin 4 =>
        fun (σ : Fin 4) (j : Fin M) =>
          firstNucleotideProb P (h + t j) (List.ofFn x) σ) ∧
      V.det ≠ 0 ∧ Ψ.det ≠ 0 ∧
      ∀ x : Fin M → Fin 4,
        centeredObservations P ν lam μ π h M t x = Ψ * V * nucleotideIndicators M x ∧
        nucleotideIndicators M x = V⁻¹ * Ψ⁻¹ * centeredObservations P ν lam μ π h M t x) := by
  have hlen : ∀ (t : ℝ), 0 ≤ t → ∀ x : List (Fin 4),
      Integrable (fun y : List (Fin 4) => (y.length : ℝ)) (P t x).toMeasure ∧
      expectedLength P t x = (x.length : ℝ) * beta lam μ t +
        gamma lam μ * (1 - beta lam μ t) / (1 - gamma lam μ) := fun t ht x =>
    ⟨integrable_length hν hlam hlamμ hπ_nonneg hπ_sum hP ht x,
      expectedLength_eq hν hlam hlamμ hπ_nonneg hπ_sum hP ht x⟩
  have hhead : ∀ (t : ℝ), 0 ≤ t → ∀ (x : List (Fin 4)) (σ : Fin 4),
      firstNucleotideProb P t x σ =
        π σ * phi ν lam μ t * (1 - eta lam μ t ^ x.length) +
        psi ν lam μ t * (∑ i : Fin x.length,
          (if x.get i = σ then 1 else 0) * eta lam μ t ^ i.val) +
        π σ * gamma lam μ * eta lam μ t := fun t ht x σ => by
    rw [firstNucleotideProb_eq hν hlam hlamμ hπ_nonneg hπ_sum hP ht x σ, headFormula, siteSum_eq]
  have hψpos : ∀ (t : ℝ), 0 ≤ t → 0 < psi ν lam μ t := fun t ht =>
    mul_pos (one_sub_gamma_mul_eta_pos hlam hlamμ ht) (Real.exp_pos _)
  have hb := beta_pos (lam := lam) (μ := μ) h
  refine ⟨hlen, fun M M' hMM' => ?_, fun x => ?_, hψpos, hhead, fun M t ht hmono => ?_⟩
  · simp only [(hlen h hh _).2, List.length_replicate, add_left_inj] at hMM'
    exact_mod_cast mul_right_cancel₀ hb.ne' hMM'
  · rw [(hlen h hh x).2]
    field_simp
    ring
  · intro Ψ V
    have hV : V.det ≠ 0 := by
      refine Matrix.det_vandermonde_ne_zero_iff.mpr fun j j' hjj => hmono.injective ?_
      have := (eta_strictMonoOn hlam hlamμ).injOn (show h + t j ∈ Set.Ici 0 from by
        simp only [Set.mem_Ici]; linarith [ht j]) (show h + t j' ∈ Set.Ici 0 from by
        simp only [Set.mem_Ici]; linarith [ht j']) hjj
      linarith
    have hΨ : Ψ.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => (hψpos _ (by linarith [ht j])).ne'
    have hH : ∀ x : Fin M → Fin 4,
        centeredObservations P ν lam μ π h M t x = Ψ * V * nucleotideIndicators M x := by
      intro x
      ext j σ
      set r := eta lam μ (h + t j) with hr
      have hsum : ∑ i : Fin (List.ofFn x).length,
          (if (List.ofFn x).get i = σ then (1 : ℝ) else 0) * r ^ i.val =
          ∑ k : Fin M, (if x k = σ then (1 : ℝ) else 0) * r ^ k.val := by
        rw [← Fin.sum_congr' (fun k : Fin M => (if x k = σ then (1 : ℝ) else 0) * r ^ k.val)
          List.length_ofFn]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
        rfl
      simp only [centeredObservations]
      rw [hhead (h + t j) (by linarith [ht j]) (List.ofFn x) σ, ← hr, hsum, Matrix.mul_apply]
      simp only [List.length_ofFn, Ψ, V, Matrix.diagonal_mul, Matrix.vandermonde_apply,
        nucleotideIndicators, ← hr, Finset.mul_sum]
      have e : ∀ k : Fin M, psi ν lam μ (h + t j) * ((if x k = σ then (1 : ℝ) else 0) * r ^ k.val) =
          psi ν lam μ (h + t j) * r ^ k.val * (if x k = σ then (1 : ℝ) else 0) :=
        fun k => by ring
      rw [Finset.sum_congr rfl fun k _ => e k]
      ring
    have hY : ∀ x : Fin M → Fin 4,
        nucleotideIndicators M x = V⁻¹ * Ψ⁻¹ * centeredObservations P ν lam μ π h M t x := by
      intro x
      rw [hH x]
      calc nucleotideIndicators M x = V⁻¹ * V * nucleotideIndicators M x := by
            rw [Matrix.nonsing_inv_mul V hV.isUnit, Matrix.one_mul]
        _ = V⁻¹ * (Ψ⁻¹ * Ψ) * V * nucleotideIndicators M x := by
            rw [Matrix.nonsing_inv_mul Ψ hΨ.isUnit, Matrix.mul_one]
        _ = V⁻¹ * Ψ⁻¹ * (Ψ * V * nucleotideIndicators M x) := by
            simp only [Matrix.mul_assoc]
    refine ⟨fun x x' hxx' => ?_, hV, hΨ, fun x => ⟨hH x, hY x⟩⟩
    have hc : centeredObservations P ν lam μ π h M t x =
        centeredObservations P ν lam μ π h M t x' := by
      ext j σ
      have := congrFun (congrFun hxx' σ) j
      simp only at this
      simp only [centeredObservations, this]
    have hYY : nucleotideIndicators M x = nucleotideIndicators M x' := by
      rw [hY x, hY x', hc]
    funext k
    have := congrFun (congrFun hYY k) (x k)
    simp only [nucleotideIndicators, ↓reduceIte] at this
    split_ifs at this with hk
    · exact hk.symm
    · exact absurd this one_ne_zero

end

end WantedExt.Biology.TKF91IdentifiabilityWanted
