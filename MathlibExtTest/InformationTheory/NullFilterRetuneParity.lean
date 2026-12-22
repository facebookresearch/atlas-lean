/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NullFilterRetuneParity
import Mathlib.Tactic

open InformationTheory Set

-- A half-magnitude signal has a genuine even-stride rival, but tick three separates it.
example : let M:=fun (s g : ℝ) (n : ℕ) => g*((-s)^n+s/(1+s)^2*(1-(-s)^n)^2)
    ∃ x∈Ioo (0:ℝ) 1,∃ G>0,M (1/2) 2 2=M x G 2 ∧ M (1/2) 2 4=M x G 4 ∧
      M (1/2) 2 3≠M x G 3 := by
  intro M; have h:=null_filter_retune_parity (1/2) 2 (by constructor <;> norm_num) (by norm_num)
  obtain ⟨x,xi,ne,G,gp,fit⟩:=h.2.2.1.mpr (by norm_num)
  exact ⟨x,xi,G,gp,fit.1,fit.2,fun e=>ne (((h.2.2.2.2 x xi G gp).mp ⟨fit.1,e⟩).1)⟩
