/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MarkovInnovationRedundancy

open InformationTheory Finset Real Set

-- A path with one transition can expose either deterministic flip law. A single reference
-- distribution cannot assign both of these outcomes probability greater than one half.
example (r : ℝ) (q : (Fin 2 → Bool) → ℝ) (hq : ∀ x, 0 < q x) (qn : ∑ x,q x=1)
    (hr : ∀ p ∈ Icc (0:ℝ) 1, let m := fun x : Fin 2 → Bool =>
      (∏ i : Fin 1, if xor (x i.castSucc) (x i.succ) then p else 1-p)/2
      ∑ x,m x * log (m x/q x) ≤ r) : log 2 ≤ r := by
  obtain ⟨u,hu,un,rad⟩ := (markov_innovation_redundancy 1 r).mp ⟨q,hq,qn,hr⟩
  let e := (Equiv.funUnique (Fin 1) Bool).symm
  have zeros := rad 0 ⟨le_rfl,zero_le_one⟩
  have ones := rad 1 ⟨zero_le_one,le_rfl⟩
  have sumB (f : (Fin 1 → Bool) → ℝ) : (∑ z,f z) = f (e true)+f (e false) := by
    rw [← e.sum_comp f,Fintype.sum_bool]
  rw [sumB] at un zeros ones
  have et : e true 0 = true := rfl
  have ef : e false 0 = false := rfl
  simp [et,ef] at zeros ones
  have small (b : Bool) (hb : u (e b) ≤ 1/2) : log 2 ≤ -log (u (e b)) := by
    have h := log_le_log (hu (e b)) hb
    rw [one_div,log_inv] at h;linarith only [h]
  by_cases hl : u (e false) ≤ 1/2
  · exact (small false hl).trans zeros
  · exact (small true (by linarith)).trans ones
