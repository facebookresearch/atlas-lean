/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.Padics.AbelianUpperBreak

/-!
# Tests for the largest upper break of a finite abelian `p`-extension

The break of the trivial filtration and relative to the whole group; the break `1` of the
filtration that is the whole group below `1` and trivial from `1` on; the largest break of the
image filtration on `G / H`; both clauses of
Fontaine–Ouyang, Corollary 1.87, for a filtration, the first one at `m = 1`; and the statement
for upper ramification groups at `m = 2`.
-/

namespace AbelianUpperBreak

variable {G : Type*} [CommGroup G]

/-- The trivial filtration has break `0` relative to every subgroup. -/
example (H : Subgroup G) : upperBreak (fun _ => (⊥ : Subgroup G)) H = 0 :=
  le_antisymm (upperBreak_le_of_le le_rfl bot_le) (upperBreak_nonneg _ _)

/-- Every filtration has break `0` relative to the whole group. -/
example (F : ℝ → Subgroup G) : upperBreak F ⊤ = 0 :=
  le_antisymm (upperBreak_le_of_le le_rfl le_top) (upperBreak_nonneg _ _)

/-- On a nontrivial group, the filtration that is the whole group below `1` and trivial from `1`
on has largest break `1`. -/
example [Nontrivial G] :
    upperBreak (fun v : ℝ => if v < 1 then (⊤ : Subgroup G) else ⊥) ⊥ = 1 := by
  refine le_antisymm (upperBreak_le_of_le zero_le_one (by simp)) (le_csInf ⟨1, by simp⟩ ?_)
  rintro v ⟨-, hv⟩
  by_contra h
  simp [not_le.mp h] at hv

/-- Through the quotient map `G → G / H`, the largest break of the image filtration is the break
relative to `H`. -/
example (F : ℝ → Subgroup G) (H : Subgroup G) :
    upperBreak (fun v => (F v).map (QuotientGroup.mk' H)) ⊥ = upperBreak F H := by
  rw [upperBreak_bot_eq_upperBreak_ker_of_map (QuotientGroup.mk' H) (fun _ => rfl),
    QuotientGroup.ker_mk']

/-- The first clause at `m = 1`: `p v_{G / G[p]} ≤ v_G`. -/
example {F : ℝ → Subgroup G} {p : ℕ} {e : ℝ} (hF : Antitone F) (hp : 1 < p)
    (h59a : ∀ v, 0 ≤ v → v ≤ e / ((p : ℝ) - 1) → ∀ s ∈ F v, s ^ p ∈ F (p * v))
    (h59b : ∀ v, e / ((p : ℝ) - 1) < v → (F v).map (powMonoidHom p) = F (v + e))
    (hfin : ∃ v, 0 ≤ v ∧ F v = ⊥) (hV : upperBreak F ⊥ ≤ p / ((p : ℝ) - 1) * e) :
    p * upperBreak F (powMonoidHom p : G →* G).ker ≤ upperBreak F ⊥ := by
  simpa using pow_mul_upperBreak_ker_le hF hp h59a h59b hfin hV 1

/-- The second clause, with `p = 2`: `v_G = v_{G / G[2]} + e` when `v_G > 2 e`. -/
example {F : ℝ → Subgroup G} {e : ℝ} (hF : Antitone F) (he : 0 ≤ e)
    (h59b : ∀ v, e / ((2 : ℕ) - 1 : ℝ) < v → (F v).map (powMonoidHom 2) = F (v + e))
    (hfin : ∃ v, 0 ≤ v ∧ F v = ⊥) (hV : 2 * e < upperBreak F ⊥) :
    upperBreak F ⊥ = upperBreak F (powMonoidHom 2 : G →* G).ker + e :=
  upperBreak_bot_eq_upperBreak_ker_add hF (by norm_num) he h59b hfin (by norm_num; linarith)

open IsLocalRing Ideal in
/-- The statement for upper ramification groups, first clause at `m = 2`. -/
example {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [MulSemiringAction G B] [FaithfulSMul G B] [Finite G] {p : ℕ} {e : ℝ} (hp : 1 < p)
    (he : 0 ≤ e)
    (h59a : ∀ v, 0 ≤ v → v ≤ e / ((p : ℝ) - 1) →
      ∀ s ∈ upperRamificationGroup G (maximalIdeal B) v,
        s ^ p ∈ upperRamificationGroup G (maximalIdeal B) (p * v))
    (h59b : ∀ v, e / ((p : ℝ) - 1) < v →
      (upperRamificationGroup G (maximalIdeal B) v).map (powMonoidHom p) =
        upperRamificationGroup G (maximalIdeal B) (v + e))
    (hV : upperBreak (upperRamificationGroup G (maximalIdeal B)) ⊥ ≤ p / ((p : ℝ) - 1) * e) :
    (p : ℝ) ^ 2 * upperBreak (upperRamificationGroup G (maximalIdeal B))
        (powMonoidHom (p ^ 2) : G →* G).ker ≤
      upperBreak (upperRamificationGroup G (maximalIdeal B)) ⊥ :=
  (upperBreak_upperRamificationGroup hp he h59a h59b).1 hV 2 (by norm_num)

end AbelianUpperBreak
