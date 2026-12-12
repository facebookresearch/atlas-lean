/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CategoricalCovarianceSpectrum
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Matrix

example (p q : Fin 3 → ℝ) (sp : (∑ i,p i)=1) (sq : (∑ i,q i)=1) (two : p 2=1/2)
    (same : (diagonal p-vecMulVec p p).charpoly=(diagonal q-vecMulVec q q).charpoly) :
    ∃ i,q i=1/2 := by
  have roots := (categorical_covariance_spectrum p q sp sq).2.1.mp same
  have member : (1/2:ℝ)∈univ.val.map q := by
    rw [←roots]; exact Multiset.mem_map.mpr ⟨2,by simp,two⟩
  obtain ⟨i,_,e⟩ := Multiset.mem_map.mp member; exact ⟨i,e⟩

example (p : Fin 3 → ℝ) (sp : (∑ i,p i)=1) (h : p 0=p 1) (pos : 0<p 0) :
    (diagonal p-vecMulVec p p).charpoly.eval (p 0)=0 := by
  exact ((categorical_covariance_spectrum p p sp sp).2.2 0 pos).mpr ⟨1,by decide,h.symm⟩
