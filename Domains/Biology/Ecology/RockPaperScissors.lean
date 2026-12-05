/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Replicator
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rock–paper–scissors: the unique interior rest point

Hofbauer and Sigmund (2003, §2.4) normalize the payoff matrix of the rock–paper–scissors game to
a zero diagonal, `A = [[0, -a₂, b₃], [b₁, 0, -a₃], [-a₁, b₂, 0]]` with losses `aᵢ` and wins `bᵢ`
(`rpsMatrix a b`, with Lean indices `0, 1, 2` for strategies `1, 2, 3`). Its replicator equation
`xᵢ' = xᵢ ((A x)ᵢ - xᵀ A x)` is the library's `MathlibExt.Biology.Dynamics.Replicator` equation
with the fitness `y ↦ A y`. A point `z` is in the interior of the simplex `S₃` (`InInterior z`)
when every `zᵢ > 0` and `∑ zᵢ = 1`.

## Main definitions

* `rpsMatrix a b`: the rock–paper–scissors payoff matrix with losses `a` and wins `b`.
* `InInterior z`: `z` is in the interior of `S₃`.
* `restWeight a b`: the weights `n`; for `aᵢ, bᵢ > 0`, `n / (n₁ + n₂ + n₃)` is the interior rest
  point.

## Main results

* `existsUnique_interiorRestPoint`: for losses `aᵢ > 0` and wins `bᵢ > 0`, the replicator
  equation of `rpsMatrix a b` has exactly one rest point in the interior of `S₃`.
* `payoff_of_isRestPoint`: for `aᵢ, bᵢ > 0`, that rest point is `n / (n₁ + n₂ + n₃)`, and every
  payoff `(A z)ᵢ`, hence also `zᵀ A z`, equals `(b₁ b₂ b₃ - a₁ a₂ a₃) / (n₁ + n₂ + n₃)`.

## Implementation notes

A point `z` of the interior of `S₃` (every `zᵢ > 0` and `∑ zᵢ = 1`) is a rest point of the
replicator equation exactly when every payoff `(A z)ᵢ` equals the mean payoff
(`Replicator.isRestPoint_iff`), that is, as `∑ zᵢ = 1`, when the three payoffs are equal. Let

  `n₁ = a₂ a₃ + a₃ b₂ + b₂ b₃`, `n₂ = a₃ a₁ + a₁ b₃ + b₃ b₁`, `n₃ = a₁ a₂ + a₂ b₁ + b₁ b₂`.

Every point `w` with `∑ wᵢ = 1` and three equal payoffs satisfies `wᵢ (n₁ + n₂ + n₃) = nᵢ`. For
`aᵢ, bᵢ > 0` every `nᵢ` is positive, and at `zᵢ = nᵢ / (n₁ + n₂ + n₃)` every payoff equals
`(b₁ b₂ b₃ - a₁ a₂ a₃) / (n₁ + n₂ + n₃)`, so `z` is the one interior rest point. As
`det A = b₁ b₂ b₃ - a₁ a₂ a₃` (`det_rpsMatrix`), for `aᵢ, bᵢ > 0` the payoff `zᵀ A z` has the sign
of `det A`. The source states existence and uniqueness; this explicit solution is derived here.

## References

* J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.) 40
  (2003), 479–519, doi:10.1090/S0273-0979-03-00988-1, §2.4.
-/

@[expose] public section

namespace Domains.Biology.Ecology.RockPaperScissors

open Matrix
open MathlibExt.Biology.Dynamics

/-- **Rock–paper–scissors matrix.** The payoff matrix `[[0, -a₂, b₃], [b₁, 0, -a₃], [-a₁, b₂, 0]]`
with losses `aᵢ` and wins `bᵢ` (indices `0, 1, 2` for strategies `1, 2, 3`). -/
def rpsMatrix (a b : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -a 1, b 2; b 0, 0, -a 2; -a 0, b 1, 0]

/-- **Interior of the simplex.** `z` is in the interior of the simplex `S₃`: every `zᵢ > 0` and
`∑ zᵢ = 1`. -/
def InInterior (z : Fin 3 → ℝ) : Prop := (∀ i, 0 < z i) ∧ ∑ i, z i = 1

-- For all real `a`, `b` and `y`, the payoffs `(A y)ᵢ` of the rock–paper–scissors matrix.
lemma rpsMatrix_mulVec (a b y : Fin 3 → ℝ) :
    rpsMatrix a b *ᵥ y =
      ![-a 1 * y 1 + b 2 * y 2, b 0 * y 0 - a 2 * y 2, -a 0 * y 0 + b 1 * y 1] := by
  ext i
  fin_cases i <;> simp [rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

-- For all real `a` and `b`, `det A = b₁ b₂ b₃ - a₁ a₂ a₃`.
lemma det_rpsMatrix (a b : Fin 3 → ℝ) :
    (rpsMatrix a b).det = b 0 * b 1 * b 2 - a 0 * a 1 * a 2 := by
  rw [Matrix.det_fin_three]
  simp [rpsMatrix]
  ring

/-- **Rest-point weights of the rock–paper–scissors game.** For losses `a` and wins `b`, the
weights `n = (a₂ a₃ + a₃ b₂ + b₂ b₃, a₃ a₁ + a₁ b₃ + b₃ b₁, a₁ a₂ + a₂ b₁ + b₁ b₂)`, with Lean
indices `0, 1, 2` for strategies `1, 2, 3`.

Source: derived here. -/
def restWeight (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * a 2 + a 2 * b 1 + b 1 * b 2, a 2 * a 0 + a 0 * b 2 + b 2 * b 0,
    a 0 * a 1 + a 1 * b 0 + b 0 * b 1]

-- For `aᵢ > 0` and `bᵢ > 0`, every weight `nᵢ` is positive.
lemma restWeight_pos {a b : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (i : Fin 3) : 0 < restWeight a b i := by
  have ha0 := ha 0
  have ha1 := ha 1
  have ha2 := ha 2
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  fin_cases i
  · change 0 < a 1 * a 2 + a 2 * b 1 + b 1 * b 2
    positivity
  · change 0 < a 2 * a 0 + a 0 * b 2 + b 2 * b 0
    positivity
  · change 0 < a 0 * a 1 + a 1 * b 0 + b 0 * b 1
    positivity

-- For all real `a` and `b`, a point `w` with `∑ wᵢ = 1` at which the three payoffs are equal
-- satisfies `wᵢ (n₁ + n₂ + n₃) = nᵢ`.
private lemma mul_sum_restWeight_eq {a b w : Fin 3 → ℝ} (hsum : ∑ i, w i = 1)
    (h01 : (rpsMatrix a b *ᵥ w) 0 = (rpsMatrix a b *ᵥ w) 1)
    (h12 : (rpsMatrix a b *ᵥ w) 1 = (rpsMatrix a b *ᵥ w) 2) (i : Fin 3) :
    w i * ∑ j, restWeight a b j = restWeight a b i := by
  rw [Fin.sum_univ_three] at hsum
  simp only [rpsMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h01 h12
  fin_cases i <;> simp [restWeight, Fin.sum_univ_three]
  · linear_combination (a 2 - b 1) * h01 + (a 1 + a 2 + b 2) * h12 +
      (a 1 * a 2 + a 2 * b 1 + b 1 * b 2) * hsum
  · linear_combination (-(a 0 + a 2 + b 0)) * h01 + (-(a 2 + b 0 + b 2)) * h12 +
      (a 2 * a 0 + a 0 * b 2 + b 2 * b 0) * hsum
  · linear_combination (a 0 + b 0 + b 1) * h01 + (b 0 - a 1) * h12 +
      (a 0 * a 1 + a 1 * b 0 + b 0 * b 1) * hsum

-- For all real `a` and `b`, every payoff at the weight vector `n` is
-- `(A n)ᵢ = b₁ b₂ b₃ - a₁ a₂ a₃`.
lemma rpsMatrix_mulVec_restWeight (a b : Fin 3 → ℝ) (i : Fin 3) :
    (rpsMatrix a b *ᵥ restWeight a b) i = b 0 * b 1 * b 2 - a 0 * a 1 * a 2 := by
  rw [rpsMatrix_mulVec]
  fin_cases i <;> simp [restWeight] <;> ring

-- For all real `a` and `b`, every payoff at `n / ∑ⱼ nⱼ` is `(b₁ b₂ b₃ - a₁ a₂ a₃) / ∑ⱼ nⱼ` (with
-- `x / 0 = 0`, both sides vanish when `∑ⱼ nⱼ = 0`).
lemma rpsMatrix_mulVec_restWeight_div (a b : Fin 3 → ℝ) (i : Fin 3) :
    (rpsMatrix a b *ᵥ fun j => restWeight a b j / ∑ k, restWeight a b k) i =
      (b 0 * b 1 * b 2 - a 0 * a 1 * a 2) / ∑ k, restWeight a b k := by
  have hsmul : (fun j => restWeight a b j / ∑ k, restWeight a b k) =
      (∑ k, restWeight a b k)⁻¹ • restWeight a b := by
    ext j
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, rpsMatrix_mulVec_restWeight, smul_eq_mul,
    inv_mul_eq_div]

-- For `aᵢ > 0` and `bᵢ > 0`, every interior rest point is `n / ∑ⱼ nⱼ`.
lemma eq_restWeight_div_of_isRestPoint {a b : Fin 3 → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) {z : Fin 3 → ℝ} (hz : InInterior z)
    (hrest : Replicator.IsRestPoint (fun y => rpsMatrix a b *ᵥ y) z) :
    z = fun i => restWeight a b i / ∑ j, restWeight a b j := by
  have hs : 0 < ∑ j, restWeight a b j :=
    Finset.sum_pos (fun j _ => restWeight_pos ha hb j) Finset.univ_nonempty
  rw [Replicator.isRestPoint_iff hz.1] at hrest
  ext i
  rw [eq_div_iff hs.ne']
  exact mul_sum_restWeight_eq hz.2 ((hrest 0).trans (hrest 1).symm)
    ((hrest 1).trans (hrest 2).symm) i

/-- **Unique interior rest point.** For losses `aᵢ > 0` and wins `bᵢ > 0`, the rock–paper–scissors
replicator equation has exactly one rest point in the interior of `S₃` (Hofbauer and Sigmund
2003, §2.4).

Source: Hofbauer and Sigmund (2003), Theorem 2 and the text before it. -/
theorem existsUnique_interiorRestPoint (a b : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) :
    ∃! z, InInterior z ∧ Replicator.IsRestPoint (fun y => rpsMatrix a b *ᵥ y) z := by
  have hn := restWeight_pos ha hb
  have hs : 0 < ∑ j, restWeight a b j := Finset.sum_pos (fun j _ => hn j) Finset.univ_nonempty
  have hpos : ∀ i, 0 < restWeight a b i / ∑ j, restWeight a b j := fun i => div_pos (hn i) hs
  have hsum : ∑ i, restWeight a b i / ∑ j, restWeight a b j = 1 := by
    rw [← Finset.sum_div, div_self hs.ne']
  refine ⟨fun i => restWeight a b i / ∑ j, restWeight a b j, ⟨⟨hpos, hsum⟩, ?_⟩, ?_⟩
  · rw [Replicator.isRestPoint_iff hpos]
    -- Every payoff equals `(b₁ b₂ b₃ - a₁ a₂ a₃) / ∑ⱼ nⱼ`, hence so does the mean payoff.
    intro i
    simp only [Replicator.meanFitness, rpsMatrix_mulVec_restWeight_div, ← Finset.sum_mul, hsum,
      one_mul]
  · rintro w ⟨hw, hwrest⟩
    exact eq_restWeight_div_of_isRestPoint ha hb hw hwrest

/-- **Payoff at the rock–paper–scissors rest point.** For losses `aᵢ > 0` and wins `bᵢ > 0`, let
`z` be the interior rest point of the replicator equation of `A = rpsMatrix a b` and
`n = restWeight a b`. Then `z = n / (n₁ + n₂ + n₃)`, and every payoff `(A z)ᵢ`, hence also the mean
payoff `zᵀ A z`, equals `(b₁ b₂ b₃ - a₁ a₂ a₃) / (n₁ + n₂ + n₃)`.

Source: derived here; Hofbauer and Sigmund (2003), §2.4, state that the rest point exists and is
unique. -/
theorem payoff_of_isRestPoint {a b : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {z : Fin 3 → ℝ} (hz : InInterior z)
    (hrest : Replicator.IsRestPoint (fun y => rpsMatrix a b *ᵥ y) z) :
    z = (fun i => restWeight a b i / ∑ j, restWeight a b j) ∧
      (∀ i, (rpsMatrix a b *ᵥ z) i =
        (b 0 * b 1 * b 2 - a 0 * a 1 * a 2) / ∑ j, restWeight a b j) ∧
      z ⬝ᵥ rpsMatrix a b *ᵥ z = (b 0 * b 1 * b 2 - a 0 * a 1 * a 2) / ∑ j, restWeight a b j := by
  have hzeq := eq_restWeight_div_of_isRestPoint ha hb hz hrest
  have hpay : ∀ i, (rpsMatrix a b *ᵥ z) i =
      (b 0 * b 1 * b 2 - a 0 * a 1 * a 2) / ∑ j, restWeight a b j := fun i => by
    rw [hzeq]
    exact rpsMatrix_mulVec_restWeight_div a b i
  refine ⟨hzeq, hpay, ?_⟩
  simp only [dotProduct, hpay, ← Finset.sum_mul, hz.2, one_mul]

end Domains.Biology.Ecology.RockPaperScissors
