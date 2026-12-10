/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlforsL2Lehto

@[expose] public section

namespace MathlibExtTest.BeurlingAhlforsL2Lehto

open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.BeurlingAhlforsL2Lehto

/-! ### Concrete sanity checks -/

/-- The `L²` norm of the Beurling--Ahlfors transform equals `1`. -/
example : beurlingNorm 2 = 1 := l2Norm

/-- `C = 1` is an admissible `L²` bound constant. -/
example : IsBound 2 1 := isBound_two_one

/-- Admissible `L^p` bounds exist on both sides of `p = 2`. -/
example : ∃ C : ℝ, 0 ≤ C ∧ IsBound 3 C := exists_isBound (by norm_num)

example : ∃ C : ℝ, 0 ≤ C ∧ IsBound (3 / 2) C := exists_isBound (by norm_num)

/-- Lehto's sharp lower bound at `p = 3` (`p* - 1 = 2`). -/
example : (2 : ℝ) ≤ beurlingNorm 3 := by
  have h := lehtoLowerBound 3 (by norm_num)
  have hp : pstar 3 = 3 := by rw [pstar]; norm_num
  linarith

/-- Lehto's sharp lower bound at the dual exponent `p = 3 / 2` (`p* - 1 = 2`). -/
example : (2 : ℝ) ≤ beurlingNorm (3 / 2) := by
  have h := lehtoLowerBound (3 / 2) (by norm_num)
  have hp : pstar (3 / 2) = 3 := by rw [pstar]; norm_num
  linarith

/-- Lehto's sharp lower bound at `p = 4` (`p* - 1 = 3`). -/
example : (3 : ℝ) ≤ beurlingNorm 4 := by
  have h := lehtoLowerBound 4 (by norm_num)
  have hp : pstar 4 = 4 := by rw [pstar]; norm_num
  linarith

/-- Lehto's sharp lower bound at `p = 4 / 3` (`p* - 1 = 3`). -/
example : (3 : ℝ) ≤ beurlingNorm (4 / 3) := by
  have h := lehtoLowerBound (4 / 3) (by norm_num)
  have hp : pstar (4 / 3) = 4 := by rw [pstar]; norm_num
  linarith

/-- Any admissible `L³` bound constant is at least `2`. -/
example {C : ℝ} (hC : 0 ≤ C) (hB : IsBound 3 C) : (2 : ℝ) ≤ C := by
  have h := pstar_sub_one_le_of_isBound (by norm_num : (1 : ℝ) < 3) hC hB
  have hp : pstar 3 = 3 := by rw [pstar]; norm_num
  linarith

/-! ### Axiom audit -/

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsL2Lehto.l2Norm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.BeurlingAhlforsL2Lehto.l2Norm

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsL2Lehto.lehtoLowerBound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.BeurlingAhlforsL2Lehto.lehtoLowerBound

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsL2Lehto.isBound_two_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.BeurlingAhlforsL2Lehto.isBound_two_one

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsL2Lehto.exists_isBound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.BeurlingAhlforsL2Lehto.exists_isBound

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsL2Lehto.pstar_sub_one_le_of_isBound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.BeurlingAhlforsL2Lehto.pstar_sub_one_le_of_isBound

end MathlibExtTest.BeurlingAhlforsL2Lehto
