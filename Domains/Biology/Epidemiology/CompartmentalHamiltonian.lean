/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import MathlibExt.Analysis.Calculus.HigherPartials
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Poisson brackets of compartmental models

The fundamental bracket matrix of a compartmental model with a distinguished last compartment,
the coordinate Poisson condition, the induced bracket of observables, and the total population.

Source: A. Ballesteros, A. Blasco and I. Gutierrez-Sagredo, "Hamiltonian structure of
compartmental epidemiological models", Physica D 413 (2020), 132656,
https://doi.org/10.1016/j.physd.2020.132656, Section 3 (Proposition 2, eqs. (30)–(33)) and the
Appendix (eqs. (82)–(85)).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.CompartmentalHamiltonian

open MetaMathlibExt (partialDeriv)

/-- Fundamental brackets of `M = n + 1` compartments, the last coordinate `x^M` (index
`Fin.last n`) being the distinguished one: zero between nondistinguished compartments,
`{x^μ, x^M} = f^μ(x^1, …, x^n)` with the rates evaluated at the first `n` coordinates, and
extended by skew-symmetry. -/
def poissonMatrix (n : ℕ) (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (x : Fin (n + 1) → ℝ) (μ ν : Fin (n + 1)) : ℝ :=
  if ν = Fin.last n then
    (if μ = Fin.last n then 0 else f (Fin.init x) μ)
  else
    (if μ = Fin.last n then -(f (Fin.init x) ν) else 0)

/-- A bracket matrix `Π` is Poisson: `Π^{μν}(x) = -Π^{νμ}(x)` and, for all `x`, `μ`, `ν`, `ρ`, the
coordinate Jacobi identity
`∑_κ (Π^{μκ} ∂_κ Π^{νρ} + Π^{νκ} ∂_κ Π^{ρμ} + Π^{ρκ} ∂_κ Π^{μν})(x) = 0`, where `∂_κ` is the
partial derivative in coordinate `κ`, taken to be `0` where it does not exist. -/
def IsPoisson (M : ℕ) (brack : (Fin M → ℝ) → Fin M → Fin M → ℝ) : Prop :=
  (∀ x μ ν, brack x μ ν = -brack x ν μ) ∧
    ∀ x μ ν ρ, ∑ κ : Fin M, (brack x μ κ * partialDeriv (fun y => brack y ν ρ) κ x +
      brack x ν κ * partialDeriv (fun y => brack y ρ μ) κ x +
      brack x ρ κ * partialDeriv (fun y => brack y μ ν) κ x) = 0

/-- The induced bracket of observables, `∑_{μν} ∂_μ g · Π^{μν} · ∂_ν h`, where `∂_μ` is the
partial derivative in coordinate `μ`, taken to be `0` where it does not exist. -/
noncomputable def poissonBracket (M : ℕ) (brack : (Fin M → ℝ) → Fin M → Fin M → ℝ)
    (g h : (Fin M → ℝ) → ℝ) (x : Fin M → ℝ) : ℝ :=
  ∑ μ : Fin M, ∑ ν : Fin M, partialDeriv g μ x * brack x μ ν * partialDeriv h ν x

/-- The total population `H(x) = ∑_μ x^μ`. -/
def hamiltonian (M : ℕ) (x : Fin M → ℝ) : ℝ :=
  ∑ μ : Fin M, x μ

/-!
## Compartmental models with conserved population are Hamiltonian

For `M = n + 1` compartments with smooth rates depending on the first `n` coordinates and
conserved total population, the fundamental bracket matrix is Poisson and each coordinate
brackets with the total population to its rate. The proof shows skew-symmetry by case analysis
on the distinguished index, the Jacobi identity by reducing each entry to a constant, a rate,
or a negated rate (rate slices along the distinguished axis are constant, so no derivative of
the rates is ever needed), and the Hamiltonian flow from the coordinate and total-population
partial derivatives with conservation closing the last row. The main result is
`compartmental_hamiltonian`; all helpers are private.

Source: A. Ballesteros, A. Blasco and I. Gutierrez-Sagredo, "Hamiltonian structure of
compartmental epidemiological models", Physica D 413 (2020), 132656,
https://doi.org/10.1016/j.physd.2020.132656, Proposition 2 and Corollary 1, and Proposition 1
for generalized SIR.
-/

open scoped ContDiff

private theorem brack_entry_zero {n : ℕ} (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (ν ρ : Fin (n + 1)) (hν : ν ≠ Fin.last n) (hρ : ρ ≠ Fin.last n) :
    (fun y => poissonMatrix n f y ν ρ) = fun _ => 0 := by
  funext y
  simp only [poissonMatrix, ite_eq_right hρ, ite_eq_right hν]

private theorem brack_entry_rate {n : ℕ} (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (μ : Fin (n + 1)) (hμ : μ ≠ Fin.last n) :
    (fun y => poissonMatrix n f y μ (Fin.last n)) = fun y => f (Fin.init y) μ := by
  funext y
  simp only [poissonMatrix, ite_eq_right hμ, ite_true]

private theorem brack_entry_neg_rate {n : ℕ} (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (ν : Fin (n + 1)) (hν : ν ≠ Fin.last n) :
    (fun y => poissonMatrix n f y (Fin.last n) ν) = fun y => -(f (Fin.init y) ν) := by
  funext y
  simp only [poissonMatrix, ite_eq_right hν, ite_true]

private theorem brack_entry_last_last {n : ℕ} (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) :
    (fun y => poissonMatrix n f y (Fin.last n) (Fin.last n)) = fun _ => 0 := by
  funext y
  simp only [poissonMatrix, ite_true]

private theorem brack_val_ne {n : ℕ} (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (x : Fin (n + 1) → ℝ) (μ κ : Fin (n + 1)) (hμ : μ ≠ Fin.last n) :
    poissonMatrix n f x μ κ = (if κ = Fin.last n then f (Fin.init x) μ else 0) := by
  simp only [poissonMatrix, ite_eq_right hμ]

private theorem brack_val_last {n : ℕ} (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (x : Fin (n + 1) → ℝ) (κ : Fin (n + 1)) :
    poissonMatrix n f x (Fin.last n) κ
      = (if κ = Fin.last n then 0 else -(f (Fin.init x) κ)) := by
  simp only [poissonMatrix, ite_true]

private theorem poissonMatrix_skew {n : ℕ} (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (x : Fin (n + 1) → ℝ) (μ ν : Fin (n + 1)) :
    poissonMatrix n f x μ ν = -poissonMatrix n f x ν μ := by
  by_cases hμ : μ = Fin.last n <;> by_cases hν : ν = Fin.last n <;> simp [poissonMatrix, hμ, hν]

private theorem pderiv_const_zero {M : ℕ} (κ : Fin M) (x : Fin M → ℝ) :
    partialDeriv (fun _ : Fin M → ℝ => 0) κ x = 0 := by
  simp only [MetaMathlibExt.partialDeriv_spec, deriv_const]

private theorem pderiv_rate_last {n : ℕ} (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (μ : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    partialDeriv (fun y : Fin (n + 1) → ℝ => f (Fin.init y) μ) (Fin.last n) x = 0 := by
  have hconst : (fun t : ℝ => f (Fin.init (x + t • Pi.single (Fin.last n) (1 : ℝ))) μ)
      = fun _ => f (Fin.init x) μ := by
    funext t
    congr 1
    funext i
    unfold Fin.init
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_apply, ite_eq_right (Fin.castSucc_ne_last i),
      smul_zero, add_zero]
  change deriv (fun t : ℝ => f (Fin.init (x + t • Pi.single (Fin.last n) (1 : ℝ))) μ) 0 = 0
  rw [hconst]
  exact deriv_const _ _

private theorem pderiv_neg_rate {n : ℕ} (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (ν κ : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    partialDeriv (fun y : Fin (n + 1) → ℝ => -(f (Fin.init y) ν)) κ x
      = -partialDeriv (fun y : Fin (n + 1) → ℝ => f (Fin.init y) ν) κ x := by
  have heq : (fun t : ℝ => -(f (Fin.init (x + t • Pi.single κ (1 : ℝ))) ν))
      = -(fun t : ℝ => f (Fin.init (x + t • Pi.single κ (1 : ℝ))) ν) := rfl
  change deriv (fun t : ℝ => -(f (Fin.init (x + t • Pi.single κ (1 : ℝ))) ν)) 0
    = -deriv (fun t : ℝ => f (Fin.init (x + t • Pi.single κ (1 : ℝ))) ν) 0
  rw [heq, deriv.neg]

private theorem poisson_jacobi {n : ℕ} (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (x : Fin (n + 1) → ℝ) (μ ν ρ : Fin (n + 1)) :
    ∑ κ : Fin (n + 1), (poissonMatrix n f x μ κ
        * partialDeriv (fun y => poissonMatrix n f y ν ρ) κ x +
      poissonMatrix n f x ν κ * partialDeriv (fun y => poissonMatrix n f y ρ μ) κ x +
      poissonMatrix n f x ρ κ * partialDeriv (fun y => poissonMatrix n f y μ ν) κ x) = 0 := by
  by_cases hμ : μ = Fin.last n
  · subst hμ
    by_cases hν : ν = Fin.last n
    · subst hν
      by_cases hρ : ρ = Fin.last n
      · subst hρ
        simp only [brack_entry_last_last, pderiv_const_zero]
        simp
      · simp only [brack_entry_neg_rate f ρ hρ, brack_entry_rate f ρ hρ,
          brack_entry_last_last, pderiv_neg_rate, pderiv_const_zero]
        refine Finset.sum_eq_zero fun κ _ => ?_
        ring
    · by_cases hρ : ρ = Fin.last n
      · subst hρ
        simp only [brack_entry_rate f ν hν, brack_entry_last_last,
          brack_entry_neg_rate f ν hν, pderiv_neg_rate, pderiv_const_zero]
        refine Finset.sum_eq_zero fun κ _ => ?_
        ring
      · simp only [brack_entry_zero f ν ρ hν hρ, brack_entry_rate f ρ hρ,
          brack_entry_neg_rate f ν hν, pderiv_const_zero]
        refine Finset.sum_eq_zero fun κ _ => ?_
        by_cases hκ : κ = Fin.last n
        · subst hκ
          simp only [pderiv_rate_last, pderiv_neg_rate, mul_zero, neg_zero, add_zero]
        · simp only [brack_val_ne f x ν κ hν, brack_val_ne f x ρ κ hρ, ite_eq_right hκ,
            mul_zero, zero_mul, add_zero]
  · by_cases hν : ν = Fin.last n
    · subst hν
      by_cases hρ : ρ = Fin.last n
      · subst hρ
        simp only [brack_entry_last_last, brack_entry_neg_rate f μ hμ,
          brack_entry_rate f μ hμ, pderiv_neg_rate, pderiv_const_zero]
        refine Finset.sum_eq_zero fun κ _ => ?_
        ring
      · simp only [brack_entry_neg_rate f ρ hρ, brack_entry_zero f ρ μ hρ hμ,
          brack_entry_rate f μ hμ, pderiv_const_zero]
        refine Finset.sum_eq_zero fun κ _ => ?_
        by_cases hκ : κ = Fin.last n
        · subst hκ
          simp only [pderiv_rate_last, pderiv_neg_rate, mul_zero, neg_zero, add_zero]
        · simp only [brack_val_ne f x μ κ hμ, brack_val_ne f x ρ κ hρ, ite_eq_right hκ,
            mul_zero, zero_mul, add_zero]
    · by_cases hρ : ρ = Fin.last n
      · subst hρ
        simp only [brack_entry_rate f ν hν, brack_entry_neg_rate f μ hμ,
          brack_entry_zero f μ ν hμ hν, pderiv_const_zero]
        refine Finset.sum_eq_zero fun κ _ => ?_
        by_cases hκ : κ = Fin.last n
        · subst hκ
          simp only [pderiv_rate_last, pderiv_neg_rate, mul_zero, neg_zero, add_zero]
        · simp only [brack_val_ne f x μ κ hμ, brack_val_ne f x ν κ hν, ite_eq_right hκ,
            mul_zero, zero_mul, add_zero]
      · simp only [brack_entry_zero f ν ρ hν hρ, brack_entry_zero f ρ μ hρ hμ,
          brack_entry_zero f μ ν hμ hν, pderiv_const_zero]
        simp

private theorem coord_pderiv {M : ℕ} (μ κ : Fin M) (x : Fin M → ℝ) :
    partialDeriv (fun y : Fin M → ℝ => y μ) κ x = (if μ = κ then 1 else 0) := by
  have h1 : HasFDerivAt (fun y : Fin M → ℝ => y μ)
      (ContinuousLinearMap.proj μ : (Fin M → ℝ) →L[ℝ] ℝ) x :=
    ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.proj μ : (Fin M → ℝ) →L[ℝ] ℝ)
  rw [MetaMathlibExt.partialDeriv_eq_fderiv_apply _ _ _ h1.differentiableAt, h1.fderiv]
  simp [Pi.single_apply]

private theorem hamil_pderiv {M : ℕ} (ν : Fin M) (x : Fin M → ℝ) :
    partialDeriv (hamiltonian M) ν x = 1 := by
  have heq : hamiltonian M
      = ⇑(∑ μ : Fin M, (ContinuousLinearMap.proj μ : (Fin M → ℝ) →L[ℝ] ℝ)) := by
    funext x
    simp [hamiltonian]
  have h1 : HasFDerivAt (hamiltonian M)
      (∑ μ : Fin M, (ContinuousLinearMap.proj μ : (Fin M → ℝ) →L[ℝ] ℝ)) x := by
    rw [heq]
    exact ContinuousLinearMap.hasFDerivAt _
  rw [MetaMathlibExt.partialDeriv_eq_fderiv_apply _ _ _ h1.differentiableAt, h1.fderiv]
  simp

private theorem row_sum_ne {n : ℕ} (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (x : Fin (n + 1) → ℝ) (μ : Fin (n + 1)) (hμ : μ ≠ Fin.last n) :
    (∑ ν : Fin (n + 1), poissonMatrix n f x μ ν) = f (Fin.init x) μ := by
  have h : ∀ κ : Fin (n + 1), poissonMatrix n f x μ κ
      = (if κ = Fin.last n then f (Fin.init x) μ else 0) :=
    fun κ => brack_val_ne f x μ κ hμ
  simp only [h, Fintype.sum_ite_eq']

private theorem row_sum_last {n : ℕ} (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (x : Fin (n + 1) → ℝ)
    (hcons : ∀ y, f y (Fin.last n) = -∑ i : Fin n, f y (Fin.castSucc i)) :
    (∑ ν : Fin (n + 1), poissonMatrix n f x (Fin.last n) ν)
      = f (Fin.init x) (Fin.last n) := by
  have h : ∀ κ : Fin (n + 1), poissonMatrix n f x (Fin.last n) κ
      = (if κ = Fin.last n then 0 else -(f (Fin.init x) κ)) :=
    fun κ => brack_val_last f x κ
  simp only [h]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ite_false, ite_true, add_zero,
    Finset.sum_neg_distrib]
  exact (hcons (Fin.init x)).symm

private theorem hamiltonian_flow {n : ℕ} (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (hcons : ∀ y, f y (Fin.last n) = -∑ i : Fin n, f y (Fin.castSucc i))
    (x : Fin (n + 1) → ℝ) (μ : Fin (n + 1)) :
    poissonBracket (n + 1) (poissonMatrix n f) (fun y => y μ) (hamiltonian (n + 1)) x
      = f (Fin.init x) μ := by
  have hcoord : ∀ α : Fin (n + 1),
      partialDeriv (fun y : Fin (n + 1) → ℝ => y μ) α x = (if μ = α then 1 else 0) :=
    fun α => coord_pderiv μ α x
  have hhamil : ∀ ν : Fin (n + 1), partialDeriv (hamiltonian (n + 1)) ν x = 1 :=
    fun ν => hamil_pderiv ν x
  have hfactor : ∀ α : Fin (n + 1),
      (∑ ν : Fin (n + 1), (if μ = α then (1 : ℝ) else 0) * poissonMatrix n f x α ν)
        = (if μ = α then (∑ ν : Fin (n + 1), poissonMatrix n f x α ν) else 0) := by
    intro α
    by_cases hα : μ = α
    · subst hα
      simp
    · simp [hα]
  simp only [poissonBracket, hcoord, hhamil, mul_one, hfactor, Fintype.sum_ite_eq]
  by_cases hμ : μ = Fin.last n
  · subst hμ
    exact row_sum_last f x hcons
  · exact row_sum_ne f x μ hμ

/-- **Compartmental models with conserved population are Hamiltonian.** For finitely many
`M = n + 1` compartments, smooth rates depending on the first `n` coordinates and satisfying
`f^M = -∑_{μ<M} f^μ` define a Poisson structure with `{x^μ, x^ν} = 0` for `μ, ν < M` and
`{x^μ, x^M} = f^μ`. Its Hamiltonian is the total population, and `{x^μ, H} = f^μ` for every `μ`.
Here `∞` means infinite differentiability, without an analyticity assumption.

The generalized SIR model is the instance `n = 2` with
`f = (-β S I + φ₁, β S I - α I + φ₂, α I - φ₁ - φ₂)` for smooth `φ₁`, `φ₂` of `(S, I)`; its
brackets are `{S, I} = 0`, `{S, R} = -β S I + φ₁`, `{I, R} = β S I - α I + φ₂`, and
`H = S + I + R`.

Source: A. Ballesteros, A. Blasco and I. Gutierrez-Sagredo, "Hamiltonian structure of
compartmental epidemiological models", Physica D 413 (2020), 132656,
https://doi.org/10.1016/j.physd.2020.132656, Proposition 2 and Corollary 1, and Proposition 1
for generalized SIR. -/
public theorem compartmental_hamiltonian (n : ℕ)
    (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (hf : ∀ μ, ContDiff ℝ ∞ (fun y => f y μ))
    (hcons : ∀ y, f y (Fin.last n) = -∑ i : Fin n, f y (Fin.castSucc i)) :
    IsPoisson (n + 1) (poissonMatrix n f) ∧
    ∀ x μ, poissonBracket (n + 1) (poissonMatrix n f) (fun y => y μ)
      (hamiltonian (n + 1)) x = f (Fin.init x) μ := by
  have _ := hf
  refine ⟨⟨fun x μ ν => poissonMatrix_skew f x μ ν, fun x μ ν ρ => poisson_jacobi f x μ ν ρ⟩,
    fun x μ => hamiltonian_flow f hcons x μ⟩

end Domains.Biology.Epidemiology.CompartmentalHamiltonian
