/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.Orthogonal.NormalForm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Integral and parity coordinates of orthogonal cycles

A cycle written in elementary coordinates vanishes at every upper end. Two such cycles
represent the same class when their free coefficients agree and their lower coefficients
agree modulo two. The possible signs of the elementary boundaries are kept in the fillings.
-/

@[expose] public noncomputable section

namespace OrthogonalCells

abbrev Index (s : Shape) (n : ℤ) (k : Kind) := {c : Cell s // weight s c = n ∧ kind s c = k}
abbrev Answer (s : Shape) (n : ℤ) := (Index s n .free → ℤ) × (Index s n .low → ZMod 2)

def read (s : Shape) (n : ℤ) : V s →ₗ[ℤ] Answer s n :=
  (LinearMap.funLeft ℤ ℤ (Subtype.val : Index s n .free → Cell s)).prod
    (LinearMap.pi fun c : Index s n .low =>
    (Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.proj c.val))

lemma sign_ne (s : Shape) (c : Cell s) : sign s c ≠ 0 := by
  intro h; have e := (mate_facts s c).2.2.2; rw [h, zero_mul] at e; contradiction

/-- **Upper-end coefficients detect integral orthogonal cycles.** In the elementary basis,
a chain is killed by twice the diagonal partner map if and only if all coefficients at
upper ends vanish. Free words and lower ends have no such restriction.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.3, printed pp. 299–300, for the two-term
factors. The coefficient test for the elementary basis is derived here. -/
theorem closed_iff (s : Shape) (x : V s) : (2 : ℤ) • diagonal s x = (0 : V s) ↔
    ∀ c, kind s c = .high → x c = 0 := by
  constructor
  · intro h c hc; have e := congrFun h (mate s c)
    have hm := (mate_facts s c).2.1.trans (congrArg flipKind hc)
    change 2 * diagonal s x (mate s c) = 0 at e
    simp only [diagonal, hm, flipKind, ↓reduceIte, (mate_facts s c).1, mul_eq_zero,
      sign_ne, false_or, OfNat.ofNat_ne_zero] at e
    exact e
  · intro h; funext c; change 2 * diagonal s x c = 0
    by_cases hc : kind s c = .low
    · have hm := (mate_facts s c).2.1.trans (congrArg flipKind hc)
      simp [diagonal, hc, h _ hm]
    · simp [diagonal, hc]

lemma read_boundary (s : Shape) (n : ℤ) (y : V s) : read s n ((2 : ℤ) • diagonal s y) = 0 := by
  apply Prod.ext
  · funext c; change 2 * diagonal s y c.val = 0; simp [diagonal, c.2.2]
  · funext c; change ((2 * diagonal s y c.val : ℤ) : ZMod 2) = 0
    rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]

def representative (s : Shape) (n : ℤ) (z : Answer s n) (c : Cell s) : ℤ :=
  if hw : weight s c = n then
    if hf : kind s c = .free then z.1 ⟨c,hw,hf⟩
    else if hl : kind s c = .low then (z.2 ⟨c,hw,hl⟩).val else 0
  else 0

lemma representative_grade (s n z) : representative s n z ∈ degree s n :=
  fun c h => by simp [representative, h]

lemma representative_closed (s n z) : (2 : ℤ) • diagonal s (representative s n z) = (0 : V s) := by
  apply (closed_iff ..).mpr; intro c h; simp [representative, h]

lemma read_representative (s n z) : read s n (representative s n z) = z := by
  apply Prod.ext <;> funext c
  · change representative s n z c.val = _; simp [representative, c.2.1, c.2.2]
  · change (representative s n z c.val : ZMod 2) = _; simp [representative, c.2.1, c.2.2]

/-- **Integral boundaries in elementary orthogonal coordinates.** A homogeneous integral
cycle is a boundary precisely when all its free coefficients vanish and each lower-end
coefficient is even. The filling can be chosen in the next degree, not just in the ungraded
module of all cell vectors.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.3, printed pp. 299–300, for the homology
summands. The boundary and filling criterion in these coordinates is derived here. -/
theorem boundary_iff (s : Shape) (n : ℤ) (x : V s) (hx : x ∈ degree s n)
    (hc : (2 : ℤ) • diagonal s x = (0 : V s)) :
    (∃ y ∈ degree s (n+1), (2 : ℤ) • diagonal s y = x) ↔ read s n x = 0 := by
  constructor
  · rintro ⟨y,-,rfl⟩; exact read_boundary ..
  · intro hr
    let y (c : Cell s) := if kind s c = .high then sign s c * (x (mate s c) / 2) else 0
    refine ⟨y, ?_, ?_⟩
    · intro c h; by_cases hk : kind s c = .high
      · have hm := (mate_facts s c).2.1.trans (congrArg flipKind hk)
        have e := mate_degree s (mate s c) hm; rw [(mate_facts s c).1] at e
        simp [y, hx _ (by omega : weight s (mate s c) ≠ n)]
      · simp [y,hk]
    · funext c; change 2 * diagonal s y c = x c
      cases hk : kind s c with
      | high => simp [diagonal, hk, (closed_iff ..).mp hc c hk]
      | free =>
        simp only [diagonal, hk, reduceCtorEq, ↓reduceIte, mul_zero]
        by_cases hw : weight s c = n
        · exact (congrFun (congrArg Prod.fst hr) ⟨c,hw,hk⟩).symm
        · exact (hx _ hw).symm
      | low =>
        have hm := (mate_facts s c).2.1.trans (congrArg flipKind hk)
        have he : (2 : ℤ) ∣ x c := by
          by_cases hw : weight s c = n
          · exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
              (congrFun (congrArg Prod.snd hr) ⟨c,hw,hk⟩)
          · simp [hx c hw]
        simp only [diagonal, hk, ↓reduceIte, y, hm, flipKind, (mate_facts s c).1,
          (mate_facts s c).2.2.1, ← mul_assoc, (mate_facts s c).2.2.2, one_mul]
        exact Int.mul_ediv_cancel' he

end OrthogonalCells
