/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TDA.PersistenceCut
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Basic.Real.Basic

open CategoryTheory Set MathlibExt.Topology.TDA.PersistenceCut

universe u

variable {k : Type u} [Field k] (V : ℝ ⥤ ModuleCat.{u} k)

-- No separate chain condition has to be established for a finite-dimensional fibre.
example (c : LowerSet ℝ) (t : {t : ℝ // t ∉ c}) [FiniteDimensional k (V.obj t.val)] :
    ∃ (s : ℝ) (_ : s ∉ c) (h : s ≤ t.val),
      imagePlus V c t = LinearMap.range (V.map (homOfLE h)).hom :=
  exists_imagePlus_eq_range V c t (.of_wellFoundedLT _)

example (c : LowerSet ℝ) (t : c) [FiniteDimensional k (V.obj t.val)]
    (h : ((c : Set ℝ)ᶜ).Nonempty) :
    ∃ (r : ℝ) (_ : r ∉ c) (htr : t.val ≤ r),
      kernelPlus V c t = LinearMap.ker (V.map (homOfLE htr)).hom :=
  exists_kernelPlus_eq_ker V c t h (.of_wellFoundedLT _)

-- Both improper cuts have the conventions needed in interval decompositions.
example (t : ℝ) : imageMinus V (⊥ : LowerSet ℝ) ⟨t, by simp⟩ = ⊥ := by
  simp [imageMinus]

example (t : ℝ) : kernelPlus V (⊤ : LowerSet ℝ) ⟨t, by simp⟩ = ⊤ := by
  simp [kernelPlus]
