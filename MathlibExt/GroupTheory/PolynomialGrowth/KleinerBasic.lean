/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.GroupTheory.GroupGrowthGenerators
public import MathlibExt.GroupTheory.PolynomialGrowth.Harmonic

/-!
# Word balls and the discrete gradient

Basic notation for Kleiner's proof that Lipschitz harmonic functions on a group of polynomial
growth form a finite-dimensional space: the finite word balls `B(1, r)` of a finite generating
family, and the squared length of the discrete gradient `|∇f(x)|² = ∑ₛ (f (x s) - f x)²`.

## Main definitions

* `MathlibExt.GroupTheory.PolynomialGrowth.Kleiner.ball`: the word ball of radius `r` about the
  identity, as a finite set.
* `MathlibExt.GroupTheory.PolynomialGrowth.Kleiner.gradSq`: the squared discrete gradient.

## References

* B. Kleiner, *A new proof of Gromov's theorem on groups of polynomial growth*, J. Amer. Math.
  Soc. 23 (2010), 815–829.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth.Kleiner

open Group

variable {G ι : Type*} [Group G]

/-- The word ball `{g | |g|_P ≤ r}` of radius `r` about the identity, for a finite generating
family `P`, as a finite set. -/
noncomputable def ball [Finite ι] (P : Generators G ι) (r : ℕ) : Finset G :=
  have : Finite {g : G | P.wordLength g ≤ r} := P.finite_wordLength_le r
  (Set.toFinite {g : G | P.wordLength g ≤ r}).toFinset

section Ball

variable [Finite ι] {P : Generators G ι}

@[simp]
theorem mem_ball {r : ℕ} {g : G} : g ∈ ball P r ↔ P.wordLength g ≤ r := by
  simp [ball]

theorem one_mem_ball (r : ℕ) : (1 : G) ∈ ball P r := by
  simp [P.wordLength_one]

theorem ball_mono {r s : ℕ} (h : r ≤ s) : ball P r ⊆ ball P s := fun _ hg =>
  mem_ball.2 ((mem_ball.1 hg).trans h)

theorem mul_mem_ball {r s : ℕ} {x y : G} (hx : x ∈ ball P r) (hy : y ∈ ball P s) :
    x * y ∈ ball P (r + s) :=
  mem_ball.2 ((P.wordLength_mul_le x y).trans (add_le_add (mem_ball.1 hx) (mem_ball.1 hy)))

theorem inv_mem_ball {r : ℕ} {x : G} : x⁻¹ ∈ ball P r ↔ x ∈ ball P r := by
  simp [P.wordLength_inv]

theorem mul_letter_mem_ball (r : ℕ) {x : G} (hx : x ∈ ball P r) (s : ι × Bool) :
    x * letter P s ∈ ball P (r + 1) :=
  mul_mem_ball hx (mem_ball.2 (wordLength_letter_le P s))

theorem card_ball (r : ℕ) : (ball P r).card = P.growth r := by
  have : Finite {g : G | P.wordLength g ≤ r} := P.finite_wordLength_le r
  rw [Generators.growth, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => mem_ball)

theorem growth_mono {r s : ℕ} (h : r ≤ s) : P.growth r ≤ P.growth s := by
  rw [← card_ball, ← card_ball]
  exact Finset.card_le_card (ball_mono h)

theorem growth_pos' (r : ℕ) : 0 < P.growth r := by
  rw [← card_ball]
  exact Finset.card_pos.2 ⟨1, one_mem_ball r⟩

/-- A left translate `x B(1, r)` of a word ball has `γ(r)` elements. -/
theorem card_ball_translate (x : G) (r : ℕ) :
    ((ball P r).map (Equiv.mulLeft x).toEmbedding).card = P.growth r := by
  rw [Finset.card_map, card_ball]

end Ball

/-- The squared length of the discrete gradient of `f : G → ℝ` at `x` for the generating family
`P`: `|∇f(x)|² = ∑ₛ (f (x * s) - f x)²`, the sum over the signed letters `s` of `P`. -/
noncomputable def gradSq [Fintype ι] (P : Generators G ι) (f : G → ℝ) (x : G) : ℝ :=
  ∑ s : ι × Bool, (f (x * letter P s) - f x) ^ 2

theorem gradSq_nonneg [Fintype ι] (P : Generators G ι) (f : G → ℝ) (x : G) :
    0 ≤ gradSq P f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gradSq_comp_mul_left [Fintype ι] (P : Generators G ι) (f : G → ℝ) (g x : G) :
    gradSq P (fun y => f (g * y)) x = gradSq P f (g * x) := by
  simp only [gradSq, mul_assoc]

theorem sq_sub_le_gradSq [Fintype ι] (P : Generators G ι) (f : G → ℝ) (x : G)
    (s : ι × Bool) : (f (x * letter P s) - f x) ^ 2 ≤ gradSq P f x :=
  Finset.single_le_sum (f := fun s => (f (x * letter P s) - f x) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ s)

end MathlibExt.GroupTheory.PolynomialGrowth.Kleiner
