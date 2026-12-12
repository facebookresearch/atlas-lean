/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TripleStrideAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p q : Fin 3 → ℝ) (pp : ∀ i,0<p i) (pq : ∀ i,0<q i) (sp : ∑ i,p i=1)
    (sq : ∑ i,q i=1) :
    let σ := Equiv.addRight (1 : Fin 3)
    let W := fun (w : Fin 3 → ℝ) (f : Fin 3 → Fin 3) i => w i*w (f i)*w (f (f i))
    let H := fun w f i => W w f i/(∑ j,W w f j)
    (∀ i,H p σ i=H q σ i) ∧ (H p id=H q id ↔ p=q) := by
  intro σ W H
  have z := triple_stride_aliases σ p q pp pq sp sq
  have one : H p σ=H q σ := by
    apply z.1.mpr; refine ⟨q 0/p 0*(q 1/p 1)*(q 2/p 2),?_⟩
    intro i; fin_cases i <;> norm_num [σ,Equiv.addRight] <;> ring
  refine ⟨congrFun one,⟨?_,?_⟩⟩
  · intro eq; apply z.2.2.mp; refine ⟨one,?_⟩
    have f : (fun i => σ (σ (σ i)))=id := by funext i; fin_cases i <;> decide
    change H p (fun i => σ (σ (σ i)))=H q (fun i => σ (σ (σ i)))
    rwa [f]
  · rintro rfl; rfl
