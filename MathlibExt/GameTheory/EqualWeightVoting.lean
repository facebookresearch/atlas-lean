/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.WeightedVoting

@[expose] public section

/-!
# Equal weights in quota voting

When all voters carry the same weight, their Shapley–Shubik shares agree for every positive
quota. Each receives `1 / n` if the quota is attainable, and zero otherwise. The distinction
matters even with positive weights: three unit voters cannot reach a quota of five.

## References

* L. S. Shapley and M. Shubik, "A Method for Evaluating the Distribution of Power in a Committee
  System", *American Political Science Review* 48 (1954), 787–792.
* M. J. Osborne and A. Rubinstein, *A Course in Game Theory* (1994), Definition 291.2 and
  the symmetry and efficiency properties in §14.4.2.
-/

namespace MathlibExt.GameTheory.WeightedVoting

open Finset MathlibExt.GameTheory.ShapleyValue

variable {Player : Type*} [Fintype Player] [DecidableEq Player]

/-- With equal weights, every voter receives the grand coalition's worth divided by the
number of voters. A positive quota above the total weight gives zero rather than `1 / n`. -/
theorem shapleyFormula_constWeight (w q : ℕ) (hq : 0 < q) (i : Player) :
    shapleyFormula (weightedGame (fun _ : Player => w) q hq) i =
      (if q ≤ Fintype.card Player * w then 1 else 0 : ℝ) / Fintype.card Player := by
  classical
  let v := weightedGame (fun _ : Player => w) q hq
  have hinv (σ : Equiv.Perm Player) (S : Set Player) : v.charFun (σ '' S) = v.charFun S := by
    obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
    have hm : σ '' (T : Set Player) = ↑(T.map σ.toEmbedding) :=
      (Finset.coe_map σ.toEmbedding T).symm
    rw [hm, weightedGame_charFun_coe, weightedGame_charFun_coe]
    simp
  have heq (j : Player) : shapleyFormula v j = shapleyFormula v i := by
    simpa using shapleyFormula_isSymmetric (Equiv.swap i j) v (hinv _) i
  have he := shapleyFormula_isEfficient v
  have hsum : (∑ j : Player, shapleyFormula v j) =
      (Fintype.card Player : ℝ) * shapleyFormula v i := by
    calc
      _ = ∑ _j : Player, shapleyFormula v i := sum_congr rfl fun j _ => heq j
      _ = _ := by simp [nsmul_eq_mul]
  have hc : 0 < Fintype.card Player := Fintype.card_pos_iff.mpr ⟨i⟩
  apply (eq_div_iff (by exact_mod_cast hc.ne' : (Fintype.card Player : ℝ) ≠ 0)).mpr
  rw [mul_comm, ← hsum, he, weightedGame_charFun_univ]
  simp

end MathlibExt.GameTheory.WeightedVoting
