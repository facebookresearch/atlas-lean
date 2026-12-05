/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.PluriharmonicConstant

@[expose] public section

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! On a compact connected charted space, a function with vanishing Levi form in the charts takes
the same value at any two points. -/

example {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
    {f : M → ℝ} (hf : ∀ x : M, ContDiffOn ℝ 2 (f ∘ (chartAt E x).symm) (chartAt E x).target)
    (hlevi : ∀ x : M, ∀ y ∈ (chartAt E x).target, ∀ v : E,
      iteratedFDeriv ℝ 2 (f ∘ (chartAt E x).symm) y ![v, v] +
        iteratedFDeriv ℝ 2 (f ∘ (chartAt E x).symm) y ![Complex.I • v, Complex.I • v] = 0)
    (x y : M) : f x = f y := by
  obtain ⟨c, hc⟩ := ChartedSpace.exists_eq_const_of_pluriharmonic hf hlevi
  rw [hc x, hc y]

/-! The hypotheses are satisfiable: a constant function meets them in any charted space. -/

example {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (c : ℝ) (x : M) :
    ContDiffOn ℝ 2 ((fun _ : M => c) ∘ (chartAt E x).symm) (chartAt E x).target :=
  contDiffOn_const

example {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (c : ℝ) (x : M) (y v : E) :
    iteratedFDeriv ℝ 2 ((fun _ : M => c) ∘ (chartAt E x).symm) y ![v, v] +
      iteratedFDeriv ℝ 2 ((fun _ : M => c) ∘ (chartAt E x).symm) y
        ![Complex.I • v, Complex.I • v] = 0 := by
  have : ((fun _ : M => c) ∘ (chartAt E x).symm) = fun _ : E => c := rfl
  rw [this, iteratedFDeriv_const_of_ne (by norm_num) c]
  simp

/-! The line lemma, for a constant function on the whole space. -/

example (c : ℝ) (y v : E) :
    HarmonicOnNhd (fun t : ℂ => (fun _ : E => c) (y + t • v)) {t : ℂ | y + t • v ∈ Set.univ} :=
  harmonicOnNhd_comp_line_of_pluriharmonic isOpen_univ contDiffOn_const
    (fun _ _ _ => by rw [iteratedFDeriv_const_of_ne (by norm_num) c]; simp) y v
