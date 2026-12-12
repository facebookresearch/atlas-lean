/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CountScoreConvexRepair
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (f : Fin 3 → ℝ) (p : Fin 3 → ℝ) (nn : ∀ i,0≤p i) (mass : (∑ i,p i)=1)
    (mean : (∑ i,p i*(i.val:ℝ))=1) :
    ∃ e : ℝ,(f 1-(∑ i,p i*f i))/2≤e ∧
      ∃ h : Fin 3 → ℝ,(∀ j,|h j-f j|≤e) ∧ h 1≤∑ i,p i*h i := by
  obtain ⟨g,least,_,_,_,best,_,_⟩ := count_score_convex_repair (n := 2) f
  let E := univ.sup' univ_nonempty (fun j => f j-g j)/2
  have bound : g 1≤∑ i,p i*f i := (least 1).2 ⟨p,⟨nn,mass,by simpa using mean⟩,rfl⟩
  refine ⟨E,?_,_,best.2,best.1 1 p ⟨nn,mass,by simpa using mean⟩⟩
  dsimp only [E]; linarith only [bound,le_sup' (fun j => f j-g j) (mem_univ (1:Fin 3))]
