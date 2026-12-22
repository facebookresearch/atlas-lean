/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HiddenPauseCancellationAudits
import Mathlib.Tactic

-- All marginal PGFs agree on [0,1]; two laps sharing the activation
-- still agree at zero. The third zero distinguishes the actual gates.
example :
    let wait := fun (a z : ℝ) => (1-a)/(1-a*z)
    let lap := fun a b q w z => wait a z*wait b z*(1-w+w*wait q z)
    let zero := fun (a b q w : ℝ) (k : ℕ) =>
      (1-w)*((1-a)*(1-b))^k+w*((1-a)*(1-b)*(1-q))^k
    (∀ z ∈ Set.Icc (0:ℝ) 1,lap (1/8) (1/4) (1/2) (6/7) z=lap (3/8) (1/4) (1/2) (2/5) z) ∧
      zero (1/8) (1/4) (1/2) (6/7) 2=zero (3/8) (1/4) (1/2) (2/5) 2 ∧
      zero (1/8) (1/4) (1/2) (6/7) 3≠zero (3/8) (1/4) (1/2) (2/5) 3 := by
  intro wait lap zero; refine ⟨?_,by norm_num [zero]⟩; intro z hz
  dsimp only [lap,wait]
  have a : 8-z≠0 := by linarith only [hz.2]
  have b : 8-3*z≠0 := by linarith only [hz.2]
  have c : 4-z≠0 := by linarith only [hz.2]
  have d : 2-z≠0 := by linarith only [hz.2]
  have a' : 1-1/8*z≠0 := by linarith only [hz.2]
  have b' : 1-3/8*z≠0 := by linarith only [hz.2]
  have c' : 1-1/4*z≠0 := by linarith only [hz.2]
  have d' : 1-1/2*z≠0 := by linarith only [hz.2]
  have b2 : 8-z*3≠0 := by linarith only [hz.2]
  field_simp [a,b,c,d,a',b',c',d',b2]; ring_nf
