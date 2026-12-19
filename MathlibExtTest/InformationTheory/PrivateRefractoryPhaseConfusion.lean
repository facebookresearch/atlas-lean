/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrivateRefractoryPhaseConfusion

namespace InformationTheory
open Refractory

-- Four successive relative changes form a chain. The first phase is unavailable at both ends.
example : let x := fun _ : ℕ => false
    let y := fun i : ℕ => decide (i < 4 ∧ i % 2 = 1)
    let A := fun i : ℕ => i ≠ 0 ∧ i ≠ 3
    ¬ common 2 x y A (fun _ => True) := by
  dsimp only
  intro hc
  have chk := ((private_refractory_phase_confusion ..).1 hc).2 0
  apply chk
  let x := fun _ : ℕ => false
  let y := fun i : ℕ => decide (i < 4 ∧ i % 2 = 1)
  let E := link 2 x y
  have a : Walk E 0 0 false := .start
  have b : Walk E 0 1 true := a.hop (by unfold E link active near x y; decide)
  have c : Walk E 0 2 false := b.hop (by unfold E link active near x y; decide)
  have d : Walk E 0 3 true := c.hop (by unfold E link active near x y; decide)
  exact ⟨⟨3,true,d,by unfold admits active; decide⟩,⟨0,false,a,by unfold admits active; decide⟩⟩

end InformationTheory
