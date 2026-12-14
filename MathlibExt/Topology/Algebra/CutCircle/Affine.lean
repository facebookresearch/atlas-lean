/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.CutCircle.Operations
public import MathlibExt.Topology.Algebra.CutCircle.Rigidity
import Mathlib.Tactic

/-!
# Global affine maps in cut coordinates
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.CutCircle

local notation "W" => Ico (0 : ℝ) 1

/-- **An integer affine circle map is globally cut-continuous only when constant or the identity.**
For an integer $n$ and intercept $0\le c<1$, the representative $x\mapsto\{nx+c\}$ is
continuous on the ordinary half-open unit interval exactly when $n=0$, or $n=1$ and $c=0$.
The first case includes every constant, not only the zero endomorphism.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§27x, Problem 27.9x, printed p. 147, for the half-open interval model and its question about
the group topology. The result here is derived. -/
theorem continuous_affine (n : ℤ) (c : W) :
    Continuous (wrapped n c.val) ↔ n = 0 ∨ (n = 1 ∧ c.val = 0) := by
  constructor
  · intro all; by_cases z : n = 0
    · exact Or.inl z
    · have pos : 0 < n := by
        by_contra! le; have neg : (n: ℝ) < 0 := by exact_mod_cast (show n < 0 by omega)
        let x := -c.val / n
        have cx : x ∈ W := by
          refine ⟨(div_nonneg_iff.mpr (Or.inr ⟨neg_nonpos.mpr c.property.1, neg.le⟩)), ?_⟩
          apply (div_lt_one_of_neg neg).mpr
          have nn : (n: ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
          linarith [c.property.2]
        obtain q|out|⟨_, p⟩ := (affine_locus _ _ ⟨x, cx⟩).mp all.continuousAt
        · exact neg.ne q
        · apply out 0; dsimp [x]; field_simp; ring
        · linarith
      have one : n = 1 ∧ c.val = 0 := by
        by_contra! bad
        have pp : (0: ℝ) < n := by exact_mod_cast pos
        let x := (1 - c.val) / n
        have xp : 0 < x := div_pos (sub_pos.mpr c.property.2) pp
        have lim : x < 1 := by
          apply (div_lt_one pp).mpr
          by_cases e : n = 1
          · have v := bad e; rw [e]; push_cast; linarith [lt_of_le_of_ne c.property.1 (Ne.symm v)]
          · have v : (1: ℝ) < n := by exact_mod_cast (show 1 < n by omega)
            linarith [c.property.1]
        obtain q|out|⟨zero, _⟩ := (affine_locus _ _ ⟨x, xp.le, lim⟩).mp all.continuousAt
        · exact pp.ne' q
        · apply out 1; dsimp [x]; field_simp; ring
        · exact xp.ne' zero
      exact Or.inr one
  · rintro (rfl | ⟨rfl, z⟩)
    · apply continuous_iff_continuousAt.mpr; intro x; exact (affine_locus ..).mpr (Or.inl (by simp))
    · have idy : wrapped (1: ℤ) c.val = id := by
        funext x; apply Subtype.ext; simp [wrapped_read, z, Int.fract_eq_self.mpr x.property]
      rw [idy]; exact continuous_id

lemma auto_only (e : UnitAddCircle ≃+ UnitAddCircle) :
    Continuous[cut, cut] e ↔ e = AddEquiv.refl _ := by
  constructor
  · intro h; rcases (rigidity e.toAddMonoidHom).mp h with z | idy
    · obtain ⟨x, hx⟩ := exists_ne (0 : UnitAddCircle); apply False.elim; apply hx; apply e.injective
      change e.toAddMonoidHom x = e.toAddMonoidHom 0; rw [z]; rfl
    · exact AddEquiv.ext fun x => DFunLike.congr_fun idy x
  · rintro rfl; let := cut; exact continuous_id

end Topology.CutCircle
