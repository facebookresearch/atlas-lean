/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PriorRiskCatalogueErrorDistance
import Mathlib.Tactic

open InformationTheory

-- Four calibrated likelihood poles suffice to hide exactly the prior 1/3, while a
-- different interior prior 2/3 distinguishes the two physical experiments.
example {I : Type*} [Fintype I] (hn : 4≤Fintype.card I) (u p : I → ℝ) (hi : Function.Injective u)
    (away : ∀ i,u i∉Set.Icc 0 1) (pos : ∀ i,0 < p i) (h1 : ∑ i,p i=1)
    (h2 : ∑ i,p i*((u i-1)/u i)=1) :
    let R := fun (w : I → ℝ) (t : ℝ) => ∑ i,w i*(1-u i)/(t-u i)
    ∃ q : I → ℝ,(∀ i,0 < q i) ∧ (∑ i,q i)=1 ∧ (∑ i,q i*((u i-1)/u i))=1 ∧
      R p (1/3)=R q (1/3) ∧ R p (2/3)≠R q (2/3) := by
  obtain ⟨q,hp,one,two,_,crit⟩ := (prior_risk_catalogue_error_distance (by omega) u p hi away pos
    h1 h2 {1/3} (by intro t ht; rcases Finset.mem_singleton.mp ht with rfl; norm_num)) |>.2.2
      (by simpa using hn)
  exact ⟨q,hp,one,two,(crit _ (by norm_num)).mpr (by simp),fun h => by
    have e := (crit _ (by norm_num : (2/3:ℝ)∈Set.Ioo 0 1)).mp h; norm_num at e⟩
