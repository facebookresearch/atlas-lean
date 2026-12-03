/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.DbarPoincare

@[expose] public section

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.DbarPoincare

open _root_.Complex
open scoped ContDiff

-- The general statement: a `∂̄`-closed `(0, 1)`-form on a polydisc is `∂̄`-exact on a smaller one.
example {n : ℕ} {f : Fin n → (Fin n → ℂ) → ℂ} (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (Metric.ball 0 2))
    (hcomp : ∀ i j, ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 2,
      barDerivAlong (f j) (Pi.single i 1) z = barDerivAlong (f i) (Pi.single j 1) z) :
    ∃ u : (Fin n → ℂ) → ℂ, ContDiffOn ℝ ∞ u (Metric.ball 0 1) ∧
      ∀ j, ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, barDerivAlong u (Pi.single j 1) z = f j z :=
  exists_contDiffOn_barDerivAlong_single_eq one_lt_two hf hcomp

-- In one variable the compatibility condition is empty: `∂u/∂z̄ = z̄` has a smooth solution on the
-- unit disc of `ℂ¹`.
example : ∃ u : (Fin 1 → ℂ) → ℂ, ContDiffOn ℝ ∞ u (Metric.ball 0 1) ∧
    ∀ z ∈ Metric.ball (0 : Fin 1 → ℂ) 1,
      barDerivAlong u (Pi.single 0 1) z = (starRingEnd ℂ) (z 0) := by
  obtain ⟨u, hu, hu'⟩ := exists_contDiffOn_barDerivAlong_single_eq (n := 1)
    (f := fun _ z => (starRingEnd ℂ) (z 0)) one_lt_two
    (fun _ => (conjCLE.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).contDiff).contDiffOn)
    (fun i j _ _ => by rw [Subsingleton.elim i j])
  exact ⟨u, hu, fun z hz => hu' 0 z hz⟩

/-- `∂/∂z̄ᵢ` of the antiholomorphic coordinate `z ↦ z̄ⱼ` is `δᵢⱼ`. -/
theorem barDerivAlong_conj_apply {n : ℕ} (i j : Fin n) (z : Fin n → ℂ) :
    barDerivAlong (fun z : Fin n → ℂ => (starRingEnd ℂ) (z j)) (Pi.single i 1) z =
      if i = j then 1 else 0 := by
  set L : (Fin n → ℂ) →L[ℝ] ℂ :=
    conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj (R := ℝ) j)
  have hL : (fun z : Fin n → ℂ => (starRingEnd ℂ) (z j)) = ⇑L := rfl
  rw [hL, barDerivAlong, L.fderiv]
  by_cases h : i = j
  · subst h
    simp [L]
    ring_nf
  · simp [L, Ne.symm h, h]

-- A non-trivial instance on the bidisc of `ℂ²`: `f₀ = z̄₁`, `f₁ = z̄₀` (the data of
-- `∂̄ (z̄₀ z̄₁)`), which satisfy `∂̄₁ f₀ = 1 = ∂̄₀ f₁` and need not have compact support.
example : ∃ u : (Fin 2 → ℂ) → ℂ, ContDiffOn ℝ ∞ u (Metric.ball 0 1) ∧
    ∀ j, ∀ z ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
      barDerivAlong u (Pi.single j 1) z = (starRingEnd ℂ) (z j.rev) :=
  exists_contDiffOn_barDerivAlong_single_eq (f := fun j z => (starRingEnd ℂ) (z j.rev))
    one_lt_two
    (fun j => (conjCLE.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j.rev).contDiff).contDiffOn)
    (fun i j z _ => by
      rw [barDerivAlong_conj_apply, barDerivAlong_conj_apply]
      fin_cases i <;> fin_cases j <;> rfl)

end MathlibExtTest.Analysis.Complex.SeveralVariables.DbarPoincare
