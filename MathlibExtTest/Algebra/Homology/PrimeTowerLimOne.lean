/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.PrimeTowerLimOne
import MathlibExt.Algebra.Homology.LimOneMittagLeffler
import Mathlib.Tactic

open CategoryTheory Limits LimOne.PrimeTower PadicInt

noncomputable section

-- Mixed signs and a digit exceeding the base: -2 + 3 * 5 - 9 is 4 modulo 27.
-- No value in the tail (here 11) can affect the residue.
example : toZModPow 3 (weightedSum 3 (fun n ↦ if n = 0 then -2 else if n = 1 then 5
    else if n = 2 then -1 else 11)) = (4 : ZMod 27) := by
  rw [weightedSum_mod]
  decide

private def alt (n : ℕ) : ℤ := if n % 2 = 0 then 1 else 0

private lemma eight_evaluation : 8 * weightedSum 3 alt = (-1 : ℤ_[3]) := by
  have h := weightedSum_tail 3 alt
  have k := weightedSum_tail 3 (fun n ↦ alt (n + 1))
  have per : (fun n ↦ alt (n + 1 + 1)) = alt := by
    funext n
    simp only [alt, show (n + 1 + 1) % 2 = n % 2 by omega]
  rw [per] at k
  change weightedSum 3 alt = (1 : ℤ_[3]) + 3 • _ at h
  change weightedSum 3 (fun n ↦ alt (n + 1)) = (0 : ℤ_[3]) + 3 • _ at k
  simp only [zero_add, nsmul_eq_mul, Nat.cast_ofNat] at h k
  linear_combination -h - 3 * k

private abbrev Q := ℤ_[3] ⧸ (Int.castAddHom ℤ_[3]).range
private abbrev q : ℤ_[3] →+ Q := QuotientAddGroup.mk' _

-- The infinite periodic tuple (1,0,1,0,...) in the genuine ternary tower product
-- projects to a class of exact order eight, not just a nonzero class killed by eight.
example :
    let tuple := (AddCommGrpCat.piIsoPi (fun _ : ℕ ↦ AddCommGrpCat.of ℤ)).inv alt
    addOrderOf (sequentialLimOneπ (tower 3) tuple) = 8 := by
  let e := (cokernelIso 3).addCommGroupIsoToAddEquiv
  let tuple := (AddCommGrpCat.piIsoPi (fun _ : ℕ ↦ AddCommGrpCat.of ℤ)).inv alt
  change addOrderOf (sequentialLimOneπ (tower 3) tuple) = 8
  rw [← e.addOrderOf_eq]
  change addOrderOf ((cokernelIso 3).hom (sequentialLimOneπ (tower 3) tuple)) = 8
  rw [cokernelIso_projection]
  let z := weightedSum 3 alt
  change addOrderOf (q z) = 8
  have hz : 8 * z = -1 := eight_evaluation
  apply (addOrderOf_eq_iff (by decide : 0 < 8)).mpr
  constructor
  · rw [← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨-1, ?_⟩
    change ((-1 : ℤ) : ℤ_[3]) = 8 • z
    rw [nsmul_eq_mul]; norm_num [hz]
  · intro m hm hmpos hzero
    rw [← map_nsmul] at hzero
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp hzero
    change (a : ℤ_[3]) = m • z at ha
    rw [nsmul_eq_mul] at ha
    have hz' : (8 : ℤ_[3]) * a = -(m : ℤ_[3]) := by linear_combination 8 * ha + (m : ℤ_[3]) * hz
    have hint : (8 : ℤ) * a = -(m : ℤ) := by
      apply Int.cast_injective (α := ℤ_[3])
      push_cast
      exact hz'
    omega

-- A nonprime multiplier (four) still has zero inverse limit; the exceptional multiplier one
-- really does not, as witnessed by the cone with value the identity at every stage.
example : IsZero (limit (tower 4)) ∧ ¬IsZero (limit (tower 1)) := by
  refine ⟨isZero_limit 4 (by decide), fun h ↦ ?_⟩
  let Z := AddCommGrpCat.of ℤ
  let c : Cone (tower 1) :=
    { pt := Z
      π := NatTrans.ofOpSequence (fun _ ↦ (𝟙 Z : Z ⟶ Z)) (fun n ↦ by
        rw [CategoryTheory.Functor.ofOpSequence_map_homOfLE_succ]
        apply ConcreteCategory.hom_ext
        intro x
        change x = (1 : ℕ) • x
        exact (one_smul ℕ x).symm) }
  have he := limit.lift_π c (Opposite.op 0)
  rw [h.eq_of_src (limit.π (tower 1) (Opposite.op 0)) 0, comp_zero] at he
  have hv := ConcreteCategory.congr_hom he (1 : ℤ)
  exact zero_ne_one (show (0 : ℤ) = 1 from hv)

-- Unlike towers with eventually stable images, the underlying type tower fails the
-- Mittag-Leffler condition for every prime, not just in the ternary example above.
open Cardinal in
example (p : ℕ) [Fact p.Prime] :
    let f := fun _ : ℕ ↦ nsmulAddMonoidHom (α := ℤ) p
    ¬ (LimOne.towerFunctor (A := fun _ ↦ ℤ) f).IsMittagLeffler := by
  intro f h
  have : Subsingleton (LimOne.limOne (A := fun _ ↦ ℤ) f) :=
    LimOne.subsingleton_limOne_of_isMittagLeffler
      ((LimOne.isMittagLeffler_iff_towerFunctor (A := fun _ ↦ ℤ) f).mpr h)
  have hc : #(LimOne.limOne (A := fun _ ↦ ℤ) f) ≤ ℵ₀ := mk_le_aleph0
  exact aleph0_lt_continuum.not_ge ((mk_limOne p).symm.le.trans hc)

-- A spike in the zeroth coordinate disappears in lim¹ although its p-adic value is k.
example (p : ℕ) [Fact p.Prime] (k : ℤ) :
    let spike (n : ℕ) := if n = 0 then k else 0
    let tuple := (AddCommGrpCat.piIsoPi (fun _ : ℕ ↦ AddCommGrpCat.of ℤ)).inv spike
    sequentialLimOneπ (tower p) tuple = 0 := by
  let x (n : ℕ) := if n = 0 then k else 0
  let tuple := (AddCommGrpCat.piIsoPi (fun _ : ℕ ↦ AddCommGrpCat.of ℤ)).inv x
  change sequentialLimOneπ (tower p) tuple = 0
  apply (cokernelIso p).addCommGroupIsoToAddEquiv.injective
  change (cokernelIso p).hom (sequentialLimOneπ (tower p) tuple) = _
  rw [cokernelIso_projection]
  have hx := weightedSum_tail p x
  have ht : (fun n ↦ x (n + 1)) = 0 := by funext n; simp [x]
  rw [ht, map_zero, smul_zero, add_zero] at hx
  change ((QuotientAddGroup.mk' _) (weightedSum p x)) =
    (cokernelIso p).addCommGroupIsoToAddEquiv 0
  rw [map_zero, hx]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨k, rfl⟩

end
