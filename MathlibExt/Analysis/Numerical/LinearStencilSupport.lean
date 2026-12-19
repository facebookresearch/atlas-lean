/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Logic.Function.DependsOn

/-!
# Exact read sets of linear stencil rows

A row of finitely supported coefficients reads precisely the sites with nonzero coefficients.
A unit input at a single site recovers its coefficient. Composing rows sums the products of
coefficients along two-step dependencies. The union of the intermediate read sets is only a
bound: paths through distinct intermediate sites can contribute terms that cancel.
-/

@[expose] public section

namespace MathlibExt.Numerical

open scoped BigOperators

variable {ι κ R : Type*} [Semiring R]

/-- Evaluate a finitely supported row on a configuration. Coefficients multiply on the left. -/
def evalStencilRow (w : ι →₀ R) (u : ι → R) : R := w.sum fun i a => a * u i

@[simp] theorem evalStencilRow_zero_input (w : ι →₀ R) :
    evalStencilRow w (fun _ => 0) = 0 := by
  simp [evalStencilRow, Finsupp.sum]

/-- A unit input at one site recovers exactly the coefficient at that site. -/
@[simp] theorem evalStencilRow_single_input (w : ι →₀ R) (i : ι) :
    evalStencilRow w (Finsupp.single i 1) = w i := by
  classical
  simp only [evalStencilRow, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finsupp.sum_ite_self_eq]

/-- Two rows act identically on all configurations only if their coefficients coincide. -/
theorem evalStencilRow_injective : Function.Injective (evalStencilRow (ι := ι) (R := R)) := by
  classical
  intro w v h
  ext i
  simpa only [evalStencilRow_single_input] using
    congrFun h (⇑(Finsupp.single i (1 : R)))

/-- A read set suffices for a row exactly when it contains all nonzero coefficients' sites. -/
theorem dependsOn_evalStencilRow_iff (w : ι →₀ R) (s : Set ι) :
    DependsOn (evalStencilRow w) s ↔ (w.support : Set ι) ⊆ s := by
  classical
  constructor
  · intro h i hi
    by_contra hnot
    have probe : evalStencilRow w (Finsupp.single i 1) = evalStencilRow w (fun _ => 0) :=
      h (fun j hj => by
        have hne : j ≠ i := fun he => hnot (he ▸ hj)
        simp [hne])
    rw [evalStencilRow_single_input, evalStencilRow_zero_input] at probe
    exact (Finsupp.mem_support_iff.mp hi) probe
  · intro h u v huv
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun a => w i * a) (huv i (h hi))

/-- The coefficient of an input site after composition is the weighted sum of its
coefficients at the intermediate sites. Only the union of those supports can contribute. -/
noncomputable def composeStencilRow (outer : κ →₀ R) (inner : κ → ι →₀ R) : ι →₀ R := by
  classical
  refine Finsupp.onFinset (outer.support.biUnion fun i => (inner i).support)
    (fun j => evalStencilRow outer fun i => inner i j) ?_
  intro j hj
  by_contra hn
  apply hj
  apply Finset.sum_eq_zero
  intro i hi
  have hz : inner i j = 0 := Finsupp.notMem_support_iff.mp
    (fun h => hn (Finset.mem_biUnion.mpr ⟨i, hi, h⟩))
  change outer i * inner i j = 0
  rw [hz, mul_zero]

@[simp] theorem composeStencilRow_apply (outer : κ →₀ R) (inner : κ → ι →₀ R) (j : ι) :
    composeStencilRow outer inner j = evalStencilRow outer (fun i => inner i j) := by
  classical
  rfl

/-- Evaluating the composed row is the same as evaluating the inner rows, then the outer row. -/
theorem evalStencilRow_compose (outer : κ →₀ R) (inner : κ → ι →₀ R) (u : ι → R) :
    evalStencilRow (composeStencilRow outer inner) u =
      evalStencilRow outer (fun i => evalStencilRow (inner i) u) := by
  classical
  let sites := outer.support.biUnion fun i => (inner i).support
  have hc : (composeStencilRow outer inner).support ⊆ sites := Finsupp.support_onFinset_subset
  have hi (i : κ) (h : i ∈ outer.support) : (inner i).support ⊆ sites :=
    fun j hj => Finset.mem_biUnion.mpr ⟨i, h, hj⟩
  unfold evalStencilRow
  rw [Finsupp.sum_of_support_subset _ hc (fun i a => a * u i) (fun _ _ => zero_mul _)]
  simp only [composeStencilRow_apply, evalStencilRow, Finsupp.sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i himem
  rw [← Finset.mul_sum]
  exact congrArg (fun a => outer i * a)
    ((inner i).sum_of_support_subset (hi i himem) (fun j a => a * u j)
      (fun _ _ => zero_mul _)).symm

/-- The exact read set of the two-step evaluation uses the summed coefficients, so it
excludes sites whose contributions cancel. -/
theorem dependsOn_twoStencilRows_iff (outer : κ →₀ R) (inner : κ → ι →₀ R) (s : Set ι) :
    DependsOn (fun u => evalStencilRow outer (fun i => evalStencilRow (inner i) u)) s ↔
      ∀ j, evalStencilRow outer (fun i => inner i j) ≠ 0 → j ∈ s := by
  have h : (fun u => evalStencilRow outer (fun i => evalStencilRow (inner i) u)) =
      evalStencilRow (composeStencilRow outer inner) :=
    funext fun u => (evalStencilRow_compose outer inner u).symm
  rw [h, dependsOn_evalStencilRow_iff]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, composeStencilRow_apply]

end MathlibExt.Numerical
