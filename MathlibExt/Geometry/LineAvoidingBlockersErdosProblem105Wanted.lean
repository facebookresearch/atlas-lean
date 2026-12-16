/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lines through two points avoiding a blocking set (Erdős Problem 105)

Erdős Problem 105 (Erdős and Purdy): let `A, B ⊆ ℝ²` be disjoint sets of size `n` and `n - 3`, with
`A` not contained in a line. Is there a line which contains at least two points of `A` and no point
of `B`?
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Geometry.LineAvoidingBlockersErdosProblem105Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #105, https://www.erdosproblems.com/105 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006722 (`EP-105`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`|B| = n - 3` is written `|A| = |B| + 3`, which excludes the degenerate `n < 3`. Lines are `line[ℝ,
p, q]` for distinct `p, q ∈ A`. Compared with the formal-conjectures statement
`ErdosProblems/105.lean` (equivalent; no code imported).
-/

/-- Erdős Problem 105: if `A, B ⊆ ℝ²` are disjoint finite sets with `|A| = n`, `|B| = n - 3` and `A`
not contained in a line, then some line through two points of `A` contains no point of `B`. -/
def lineAvoidingBlockers : Prop :=
  ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint A B → A.card = B.card + 3 →
    ¬ Collinear ℝ (A : Set (EuclideanSpace ℝ (Fin 2))) →
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q]

/-- The point of the plane with integer coordinates `p`. -/
def intPoint (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := !₂[(p.1 : ℝ), (p.2 : ℝ)]

/-- `intPoint` is injective. -/
theorem intPoint_injective : Function.Injective intPoint := by
  intro p q h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  have h0' : (p.1 : ℝ) = q.1 := by simpa [intPoint] using h0
  have h1' : (p.2 : ℝ) = q.2 := by simpa [intPoint] using h1
  exact Prod.ext (by exact_mod_cast h0') (by exact_mod_cast h1')

/-- The cross product `(q - p) × (r - p)` of integer points, which vanishes exactly when `r` lies
on the line through `p` and `q` (for `p ≠ q`). -/
def cross (p q r : ℤ × ℤ) : ℤ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- If `p ≠ q` and `(q - p) × (r - p) = 0` then `r` lies on the line through `p` and `q`. -/
theorem intPoint_mem_line (p q r : ℤ × ℤ) (hpq : p ≠ q) (h : cross p q r = 0) :
    intPoint r ∈ line[ℝ, intPoint p, intPoint q] := by
  have h' : ((q.1 : ℝ) - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [cross, Int.cast_sub, Int.cast_mul, Int.cast_zero] at this
    linarith
  by_cases hx : p.1 = q.1
  · have hy : p.2 ≠ q.2 := fun hy => hpq (Prod.ext hx hy)
    have hy' : (q.2 : ℝ) - p.2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hy.symm)
    have hx' : (q.1 : ℝ) = p.1 := by exact_mod_cast hx.symm
    have hr : (r.1 : ℝ) = p.1 := by
      rw [hx'] at h'
      have : (q.2 - p.2 : ℝ) * (r.1 - p.1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hy'
      · linarith
    have : intPoint r =
        AffineMap.lineMap (intPoint p) (intPoint q) (((r.2 : ℝ) - p.2) / (q.2 - p.2)) := by
      ext i
      fin_cases i
      · simp [intPoint, AffineMap.lineMap_apply, hr, hx']
      · simp [intPoint, AffineMap.lineMap_apply]
        field_simp
        ring
    rw [this]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · have hx' : (q.1 : ℝ) - p.1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast Ne.symm hx)
    have : intPoint r =
        AffineMap.lineMap (intPoint p) (intPoint q) (((r.1 : ℝ) - p.1) / (q.1 - p.1)) := by
      ext i
      fin_cases i
      · simp [intPoint, AffineMap.lineMap_apply]
        field_simp
        ring
      · simp [intPoint, AffineMap.lineMap_apply]
        field_simp
        linarith
    rw [this]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- The twelve points of `A` (Xichuan's first configuration), as integer coordinate pairs:
`(0, 6930)`, `(0, 7920)`, `(13860, 0)`, `(5544, 5544)`, `(3465, 6930)`, `(2520, 7560)`,
`(18480, 0)`, `(9240, 4620)`, `(6160, 6160)`, `(4620, 6930)`, `(11880, 3960)`, `(8316, 5544)`. -/
def pointsA : Finset (ℤ × ℤ) :=
  {(0, 6930), (0, 7920), (13860, 0), (5544, 5544), (3465, 6930), (2520, 7560), (18480, 0),
    (9240, 4620), (6160, 6160), (4620, 6930), (11880, 3960), (8316, 5544)}

/-- The nine points of `B`, the blockers, as integer coordinate pairs:
`(0, 9240)`, `(-13860, 13860)`, `(27720, 0)`, `(6930, 6930)`, `(3960, 7920)`,
`(-55440, 27720)`, `(11088, 5544)`, `(5940, 5940)`, `(-5544, 11088)`. Every line through two
distinct points of `A` contains one of them (`exists_cross_eq_zero`). -/
def pointsB : Finset (ℤ × ℤ) :=
  {(0, 9240), (-13860, 13860), (27720, 0), (6930, 6930), (3960, 7920), (-55440, 27720),
    (11088, 5544), (5940, 5940), (-5544, 11088)}

/-- `|A| = 12`. -/
theorem pointsA_card : pointsA.card = 12 := by decide +kernel

/-- `|B| = 9 = |A| - 3`. -/
theorem pointsB_card : pointsB.card = 9 := by decide +kernel

/-- `A` and `B` are disjoint. -/
theorem disjoint_pointsA_pointsB : Disjoint pointsA pointsB := by decide +kernel

/-- Every line through two distinct points of `A` meets `B`: for each ordered pair there is a point
of `B` with vanishing cross product. This is a finite check over `12 · 11` pairs and `9` points. -/
theorem exists_cross_eq_zero :
    ∀ p ∈ pointsA, ∀ q ∈ pointsA, p ≠ q → ∃ b ∈ pointsB, cross p q b = 0 := by
  decide +kernel

/-- `A` is not contained in a line: `(0, 6930)`, `(0, 7920)` and `(13860, 0)` are not collinear. -/
theorem not_collinear_pointsA :
    ¬ Collinear ℝ ((pointsA.image intPoint : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have m0 : intPoint (0, 6930) ∈
      ((pointsA.image intPoint : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨_, by decide +kernel, rfl⟩
  have m1 : intPoint (0, 7920) ∈
      ((pointsA.image intPoint : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨_, by decide +kernel, rfl⟩
  have m2 : intPoint (13860, 0) ∈
      ((pointsA.image intPoint : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨_, by decide +kernel, rfl⟩
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem m0).1 h
  obtain ⟨r1, h1⟩ := hv _ m1
  obtain ⟨r2, h2⟩ := hv _ m2
  have a0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h1
  have a1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h1
  have b0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h2
  have a0' : (0 : ℝ) = r1 * v 0 := by simpa [intPoint] using a0
  have a1' : (7920 : ℝ) = r1 * v 1 + 6930 := by simpa [intPoint] using a1
  have b0' : (13860 : ℝ) = r2 * v 0 := by simpa [intPoint] using b0
  have hr1 : r1 ≠ 0 := by
    rintro rfl
    norm_num at a1'
  have hv0 : v 0 = 0 := by
    rcases mul_eq_zero.1 a0'.symm with h | h
    · exact absurd h hr1
    · exact h
  rw [hv0] at b0'
  norm_num at b0'

/--
Resolved false, as `erdosproblems.com/105` lists it: Xichuan's explicit configuration of `12`
points `A` and `9` points `B` (integer coordinates, `pointsA` and `pointsB`) has `A` not on a line,
`A` and `B` disjoint, `|A| = |B| + 3`, and every line through two points of `A` meets `B`
(`exists_cross_eq_zero`, a finite check of cross products). Source: T. F. Bloom, Erdős Problems,
Problem #105, https://www.erdosproblems.com/105 (status DISPROVED (LEAN)); resolution: Xichuan,
three explicit counterexamples in the erdosproblems.com/105 comments, erdosproblems.com/105: 'This
has been disproved by Xichuan in the comments, who has found three explicit counterexamples'.
-/
theorem lineAvoidingBlockers_refuted : ¬ lineAvoidingBlockers := by
  intro h
  obtain ⟨p, hp, q, hq, hpq, hB⟩ := h (pointsA.image intPoint) (pointsB.image intPoint)
    (by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 hb
      obtain rfl := intPoint_injective hxy
      exact Finset.disjoint_left.1 disjoint_pointsA_pointsB hx hy)
    (by
      rw [Finset.card_image_of_injective _ intPoint_injective,
        Finset.card_image_of_injective _ intPoint_injective, pointsA_card, pointsB_card])
    not_collinear_pointsA
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
  have hne : p' ≠ q' := fun e => hpq (by rw [e])
  obtain ⟨b, hb, hcross⟩ := exists_cross_eq_zero p' hp' q' hq' hne
  exact hB (intPoint b) (Finset.mem_image_of_mem _ hb) (intPoint_mem_line p' q' b hne hcross)

end MathlibExt.Geometry.LineAvoidingBlockersErdosProblem105Wanted
