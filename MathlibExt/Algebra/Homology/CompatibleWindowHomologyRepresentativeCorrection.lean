/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OriginalCycleBoundaryRepresentativeCorrection

/-!
# Recursive original window-cycle representatives with unchanged classes

Let $W_r$ be a sequence of original cochain complexes and
$\rho_r:W_{r+1}\to W_r$ their actual cochain bonding maps. Fix original
cycle-quotient classes $c_r$ in degree $n$. Assume their finite-stage
compatibility is expressed by an actual incoming-boundary difference: whenever
$x$ and $y$ represent $c_r$ and $c_{r+1}$, the original difference
$\rho_r^n(y)-x$ lies in $B^n(W_r)$. Assume also that each original component
$\rho_r^{n-1}$ lifts the incoming terms.

Start with any representative of $c_0$. At each next step choose a representative
of $c_{r+1}$ and subtract the differential of a lifted boundary primitive. The
result agrees exactly under the original bonding map and has the same original
class. Natural-number recursion therefore produces compatible original cycles,
retaining every prescribed class. No compatible-family outcome is an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex

namespace HomologicalComplex

variable {R : Type*} [Ring R]
  (W : ℕ → CochainComplex (ModuleCat R) ℤ)
  (bond : ∀ r, W (r + 1) ⟶ W r) (n : ℤ)

/-- **Finite-stage boundary correction constructs compatible original cycles.**
For original classes $c_r$, actual incoming-boundary compatibility and
surjectivity of the original degree-$n-1$ bonding components yield cycles
$w_r$ with exactly those classes and $\rho_r^n(w_{r+1})=w_r$.

Source: derived here. -/
lemma compatibleOriginalWindowCycleRepresentatives_exist
    (c : ∀ r, originalModuleCycleHomology (W r) n)
    (hlift : ∀ r, Function.Surjective ((bond r).f ((ComplexShape.up ℤ).prev n)))
    (hboundary : ∀ r (x : originalModuleCycles (W r) n)
        (y : originalModuleCycles (W (r + 1)) n),
      originalModuleCycleHomologyProjection (W r) n x = c r →
      originalModuleCycleHomologyProjection (W (r + 1)) n y = c (r + 1) →
        (bond r).f n y.val - x.val ∈ originalModuleBoundaries (W r) n) :
    ∃ w : ∀ r, originalModuleCycles (W r) n,
      (∀ r, originalModuleCycleHomologyProjection (W r) n (w r) = c r) ∧
        ∀ r, (bond r).f n (w (r + 1)).val = (w r).val := by
  classical
  let P (r : ℕ) := {x : originalModuleCycles (W r) n //
    originalModuleCycleHomologyProjection (W r) n x = c r}
  obtain ⟨x0, hx0⟩ := originalModuleCycleHomologyProjection_surjective (W 0) n (c 0)
  let start : P 0 := ⟨x0, hx0⟩
  have hstep (r : ℕ) (x : P r) :
      ∃ y : P (r + 1), (bond r).f n y.val.val = x.val.val := by
    obtain ⟨y, hy⟩ := originalModuleCycleHomologyProjection_surjective
      (W (r + 1)) n (c (r + 1))
    obtain ⟨y', hmap, hclass⟩ := originalCycleRepresentative_correct_of_boundaryDifference
      (W r) (W (r + 1)) n (bond r) x.val y
      (hboundary r x.val y x.property hy) (hlift r)
    exact ⟨⟨y', hclass.trans hy⟩, hmap⟩
  let next (r : ℕ) (x : P r) : P (r + 1) := Classical.choose (hstep r x)
  let w : ∀ r, P r := Nat.rec start (fun r x => next r x)
  refine ⟨fun r => (w r).val, fun r => (w r).property, ?_⟩
  intro r
  change (bond r).f n (next r (w r)).val.val = (w r).val.val
  exact Classical.choose_spec (hstep r (w r))

end HomologicalComplex
