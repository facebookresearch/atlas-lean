/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The CFN three-sunlet variety

The four consistent Fourier coordinates of the three-leaf cycle are `000`, `011`, `101`,
and `110`. The unnormalized complex model is dense in the whole four-dimensional affine
space. This is the triangle base case of the dimension formula for CFN networks; the
probability normalization `q₀₀₀ = 1` is not part of that affine model.
-/

@[expose] public section

namespace Phylogenetics

open MvPolynomial

/-- For the CFN model (group of order two, trivial automorphism subgroup) on the three-sunlet,
let `w` assign two unrestricted complex Fourier weights to each of its six edges. Edges `0`,
`1`, `2` are pendant, `3`, `5` enter the reticulation next to the first leaf, and `4` is the
remaining cycle edge. The coordinate indexed by `(a,b)` has leaf labels `(a,b,c)` with
`c = a xor b`. It is the product of the three pendant weights times
`w 3 a * w 4 c + w 5 a * w 4 b`, the two displayed-tree contributions.

Sources: Gross, Krone and Martin, *Dimensions of Level-1 Group-Based Phylogenetic Networks*
(2024), §2.2, equations (1)–(3), https://doi.org/10.1007/s11538-024-01314-z. -/
noncomputable def cfnTriangleFourier (w : Fin 6 → Bool → ℂ) (ab : Bool × Bool) : ℂ :=
  let a := ab.1
  let b := ab.2
  let c := Bool.xor a b
  w 0 a * w 1 b * w 2 c * (w 3 a * w 4 c + w 5 a * w 4 b)

private theorem mem_range_triangle (q : Bool × Bool → ℂ)
    (h : q (false, true) ^ 2 - q (false, false) ^ 2 ≠ 0) :
    q ∈ Set.range cfnTriangleFourier := by
  let x := q (false, false)
  let y := q (false, true)
  let z := q (true, false)
  let t := q (true, true)
  let d := y ^ 2 - x ^ 2
  have hd : d ≠ 0 := h
  let l := (y * z - x * t) / d
  let r := (y * t - x * z) / d
  have hz : l * y + r * x = z := by
    dsimp only [l, r]
    field_simp [hd]
    dsimp only [d]
    ring
  have ht : l * x + r * y = t := by
    dsimp only [l, r]
    field_simp [hd]
    dsimp only [d]
    ring
  refine ⟨![fun _ => 1, fun _ => 1, fun _ => 1, fun a => if a then l else 1,
    fun b => if b then y else x, fun a => if a then r else 0], ?_⟩
  funext ⟨a, b⟩
  cases a <;> cases b
  · simp [cfnTriangleFourier, x]
  · simp [cfnTriangleFourier, y]
  · simpa [cfnTriangleFourier] using hz
  · simpa [cfnTriangleFourier] using ht

/-- With unrestricted complex edge weights for the CFN three-sunlet, the vanishing ideal of
its four consistent Fourier coordinates is zero. Thus the parametrization has Zariski-dense
image; the proof explicitly solves for the two reticulation weights when `q₀₁₁² ≠ q₀₀₀²`.

Sources: Gross, Krone and Martin, *Dimensions of Level-1 Group-Based Phylogenetic Networks*
(2024), §2.2 and Theorem 17 (three-leaf CFN case), https://doi.org/10.1007/s11538-024-01314-z.
The explicit solution on the indicated open set is derived here. -/
theorem cfnTriangle_vanishingIdeal : vanishingIdeal ℂ (Set.range cfnTriangleFourier) = ⊥ := by
  let d : MvPolynomial (Bool × Bool) ℂ := X (false, true) ^ 2 - X (false, false) ^ 2
  have hd : d ≠ 0 := by
    intro h
    have h' := congrArg (eval (fun i : Bool × Bool => if i.2 then (1 : ℂ) else 0)) h
    simp [d] at h'
  refine le_antisymm (fun p hp => Ideal.mem_bot.mpr ?_) bot_le
  suffices h : p * d = 0 from (mul_eq_zero.mp h).resolve_right hd
  apply MvPolynomial.funext
  intro q
  rw [map_mul, map_zero]
  by_cases hq : q (false, true) ^ 2 - q (false, false) ^ 2 = 0
  · simp [d, hq]
  · have hz : eval q p = 0 := (mem_vanishingIdeal_iff.mp hp) q (mem_range_triangle q hq)
    rw [hz, zero_mul]

private theorem dim_triangle_space : ringKrullDim (MvPolynomial (Bool × Bool) ℂ) = 4 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  norm_num [Nat.card_eq_fintype_card, Fintype.card_prod]

/-- For the CFN model on a three-leaf sunlet with unrestricted complex Fourier edge weights,
the affine dimension of the Zariski closure of its image (the Krull dimension of the complex
coordinate ring) is four.

Sources: Gross, Krone and Martin, *Dimensions of Level-1 Group-Based Phylogenetic Networks*
(2024), Theorem 17, fourth case, https://doi.org/10.1007/s11538-024-01314-z. -/
theorem cfnTriangle_dimension :
    ringKrullDim (MvPolynomial (Bool × Bool) ℂ ⧸ vanishingIdeal ℂ (Set.range cfnTriangleFourier)) =
      4 := by
  rw [cfnTriangle_vanishingIdeal, (RingEquiv.quotientBot _).ringKrullDim, dim_triangle_space]

/-- For any set `S` of three-leaf CFN Fourier vectors over the complex numbers whose
all-zero coordinate is always one, the dimension of its complex coordinate ring plus one
is at most four. In particular, imposing probability normalization cannot give the affine
four-dimensional variety of the unrestricted edge weights.

Sources: Derived here from the normalization equation `q₀₀₀ = 1`, in contrast with the
unrestricted Fourier parametrization in Gross, Krone and Martin, *Dimensions of Level-1
Group-Based Phylogenetic Networks* (2024), §2.2, https://doi.org/10.1007/s11538-024-01314-z. -/
theorem cfnTriangle_normalized_dimension_bound (S : Set (Bool × Bool → ℂ))
    (h : ∀ q ∈ S, q (false, false) = 1) :
    ringKrullDim (MvPolynomial (Bool × Bool) ℂ ⧸ vanishingIdeal ℂ S) + 1 ≤ 4 := by
  let p : MvPolynomial (Bool × Bool) ℂ := X (false, false) - 1
  have hp : p ≠ 0 := by
    intro he
    have he' := congrArg (eval (fun _ : Bool × Bool => (0 : ℂ))) he
    simp [p] at he'
  have hmem : p ∈ vanishingIdeal ℂ S := by
    apply mem_vanishingIdeal_iff.mpr
    intro q hq
    simp [p, h q hq]
  rw [← dim_triangle_space]
  exact ringKrullDim_succ_le_of_surjective _ Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_of_ne_zero hp) (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)

end Phylogenetics
