/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.LinearizedIncentiveCompatibility
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases

/-!
# Tests for the linearized sufficient condition for global incentive compatibility

* For a density that is affine in a one-dimensional action, `f(x | a) = p(x) + a q(x)`, the
  linearized density is the density itself, so the condition of the theorem holds with equality and
  every locally incentive compatible contract is globally incentive compatible when the cost is
  convex.
* With no signals to pay on (`X = ∅`), local incentive compatibility says that `a*` is a critical
  point of the cost, and the theorem says that a critical point of a convex cost minimizes it.
-/

@[expose] public section

open MeasureTheory Domains.Economics.LinearizedIncentiveCompatibility

namespace DomainsTest.Economics.LinearizedIncentiveCompatibility

variable {n : ℕ}

-- The partial derivative in the action of `p(x) + a q(x)` is `q(x)`.
theorem lineDeriv_affine (p q : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (astar : Fin 1 → ℝ) :
    lineDeriv ℝ (fun a : Fin 1 → ℝ => p x + a 0 * q x) astar (Pi.single 0 1) = q x := by
  have h : HasLineDerivAt ℝ (fun a : Fin 1 → ℝ => p x + a 0 * q x) (q x) astar (Pi.single 0 1) := by
    show HasDerivAt (fun t : ℝ => p x +
      (astar + t • (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ)) 0 * q x) (q x) 0
    have hfun : (fun t : ℝ => p x +
        (astar + t • (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ)) 0 * q x) =
        fun t => p x + (astar 0 + t) * q x := by
      funext t
      simp
    rw [hfun]
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (astar 0)).mul_const (q x)).const_add (p x)
  exact h.lineDeriv

/-- For a density affine in a one-dimensional action, every locally incentive compatible contract
is globally incentive compatible when the cost is convex: the linearized density is the density. -/
example {X : Set (Fin n → ℝ)} {A : Set (Fin 1 → ℝ)} (p q : (Fin n → ℝ) → ℝ) (v : ℝ → ℝ)
    (c : (Fin 1 → ℝ) → ℝ) (w : (Fin n → ℝ) → ℝ) (hc : ConvexOn ℝ A c) {astar : Fin 1 → ℝ}
    (hastar : astar ∈ A) (hcd : DifferentiableAt ℝ c astar)
    (hEU : IntegrableOn (fun x => v (w x) * (p x + astar 0 * q x)) X)
    (hq : IntegrableOn (fun x => v (w x) * q x) X)
    (hLIC : ∫ x in X, v (w x) * q x = lineDeriv ℝ c astar (Pi.single 0 1)) :
    ∀ a ∈ A, (∫ x in X, v (w x) * (p x + a 0 * q x)) - c a ≤
      (∫ x in X, v (w x) * (p x + astar 0 * q x)) - c astar := by
  refine globallyIncentiveCompatible_of_linearized (fun x a => p x + a 0 * q x) v c w hc hastar
    hcd hEU (fun j => ?_) (fun a _ => le_of_eq ?_)
  · fin_cases j
    simp only [Fin.zero_eta, lineDeriv_affine]
    exact ⟨hq, hLIC⟩
  · congr 1
    funext x
    rw [Fin.sum_univ_one, lineDeriv_affine]
    ring

/-- With no signals to pay on, the theorem says that a critical point of a convex cost, where all
partial derivatives vanish, minimizes it. -/
example {m : ℕ} {A : Set (Fin m → ℝ)} (c : (Fin m → ℝ) → ℝ) (hc : ConvexOn ℝ A c)
    {astar : Fin m → ℝ} (hastar : astar ∈ A) (hcd : DifferentiableAt ℝ c astar)
    (hcrit : ∀ j, lineDeriv ℝ c astar (Pi.single j 1) = 0) (a : Fin m → ℝ) (ha : a ∈ A) :
    c astar ≤ c a := by
  have h := globallyIncentiveCompatible_of_linearized (X := (∅ : Set (Fin 0 → ℝ)))
    (fun _ _ => 0) id c (fun _ => 0) hc hastar hcd (by simp) (fun j => ⟨by simp, by simp [hcrit j]⟩)
    (fun _ _ => by simp) a ha
  simp only [Measure.restrict_empty, integral_zero_measure] at h
  linarith

end DomainsTest.Economics.LinearizedIncentiveCompatibility
