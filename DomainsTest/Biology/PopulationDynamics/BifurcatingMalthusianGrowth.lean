/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.BifurcatingMalthusianGrowth

@[expose] public section

open MeasureTheory ProbabilityTheory BifurcatingPopulation Set
open scoped ENNReal

-- A positive solution of the root equation determines the half-line without supplying any
-- information about the convergence set as a hypothesis.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : List Bool → Ω → ℝ} (hm : ∀ v, Measurable (T v)) (hp : ∀ᵐ ω ∂μ, 0 < T [] ω)
    (hind : iIndepFun (fun n : ℕ => T (List.replicate n false)) μ)
    (hid : ∀ i j : ℕ, IdentDistrib (T (List.replicate i false)) (T (List.replicate j false)) μ μ)
    {g : ℝ} (hg : 0 < g) (he : 2 * mgf (T []) μ (-g) = 1) : convergenceSet T μ = Ioi g := by
  obtain ⟨ν, _, _, hunique, hset⟩ := iid_characteristic hm hp hind hid
  rwa [hunique g hg he]

-- Sisters share their birth date, independently of their own lifetimes.
example {Ω : Type*} (T : List Bool → Ω → ℝ) (v : List Bool) :
    birthDate T (true :: v) = birthDate T (false :: v) := rfl

-- Only lifetimes on the ancestral path enter a granddaughter's birth date.
example {Ω : Type*} (T : List Bool → Ω → ℝ) (ω : Ω) :
    birthDate T [false, true] ω = T [] ω + T [true] ω := by simp [birthDate]

-- With unit lifetimes the generation number is the birth date, and the root alone lives at zero.
private lemma unit_birth (v : List Bool) :
    birthDate (fun _ (_ : Unit) => (1 : ℝ)) v () = v.length := by
  induction v with
  | nil => simp [birthDate]
  | cons b v ih => simpa [birthDate, List.length_cons] using congrArg (· + (1 : ℝ)) ih

example : population (fun _ (_ : Unit) => (1 : ℝ)) 0 () = 1 := by
  simp [population, Set.indicator_apply, unit_birth]
  intro i
  positivity

-- A deterministic root of lifetime two followed by a residual time three gives birth at five;
-- equality belongs to the birth event, while time four is too early.
example (P : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel P] :
    nextLineageLaw P (Kernel.const ℝ (Measure.dirac 3)) 2 (Iic 5) = 1 ∧
      nextLineageLaw P (Kernel.const ℝ (Measure.dirac 3)) 2 (Iic 4) = 0 := by
  constructor <;> rw [nextLineageLaw_Iic] <;> norm_num [Measure.dirac_apply' _ measurableSet_Iic]
