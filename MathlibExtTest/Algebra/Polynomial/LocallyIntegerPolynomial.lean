/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial

/-! # Tests for locally integer polynomial functions -/

open MetaMathlibExt Polynomial Filter

-- On an infinite domain a single exceptional input must also be a zero.
example {U : Set ℤ} (hU : U.Infinite) {f : U → ℤ} (hf : f ∈ lipSubring U)
    (a : U) (ha : ∀ x ≠ a, f x = 0) : f a = 0 := by
  have := hU.to_subtype
  have hinf := Set.infinite_univ.sdiff (Set.finite_singleton a)
  have hz := lip_eq_zero_of_infinite_zeros hf
    (hinf.mono fun x (hx : x ∈ (Set.univ : Set U) \ {a}) => ha x hx.2)
  exact congrFun hz a

-- A single zero is possible for a nonzero locally integer polynomial function.
example (a : ℤ) :
    {x : (Set.univ : Set ℤ) | (polynomialToLIP Set.univ (X - C a) : _ → ℤ) x = 0} =
      {⟨a, Set.mem_univ a⟩} := by
  ext x
  simp [Subtype.ext_iff, sub_eq_zero]

-- Interpolation at a single node gives a constant polynomial, even away from the node.
example (a b : ℤ) (f : ℤ → ℤ) : (interpolationPoly {a} f).eval (b : ℚ) = f a := by
  have h : interpolationPoly {a} f = C (f a : ℚ) := by
    refine eq_of_degrees_lt_of_eval_index_eq ({a} : Finset ℤ) (v := fun z : ℤ => (z : ℚ))
      Int.cast_injective.injOn (degree_interpolationPoly_lt _ _) (degree_C_le.trans_lt ?_) ?_
    · simp
    · intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      simpa using eval_interpolationPoly (X := {x}) f (x := x) (by simp)
  rw [h, eval_C]

-- The coordinate function can be cancelled even though it vanishes at zero.
example (f g : lipSubring Set.univ)
    (h : polynomialToLIP Set.univ X * f = polynomialToLIP Set.univ X * g) : f = g := by
  have := lipSubring_isDomain (Set.infinite_univ (α := ℤ))
  apply mul_left_cancel₀ _ h
  intro hX
  have h1 := congrArg (fun p : lipSubring Set.univ => p.val ⟨1, Set.mem_univ 1⟩) hX
  simp at h1

-- The backward difference of the square function is 2x - 1 on all integers.
example : (fun x : (Set.univ : Set ℤ) => 2 * (x : ℤ) - 1) ∈ lipSubring Set.univ := by
  have h := lip_univ_sub_shift (polynomialToLIP Set.univ (X ^ 2)).property
  convert h using 1
  funext x
  simp only [polynomialToLIP_apply, eval_pow, eval_X]
  ring

-- A single negative prime value repeated on an infinite domain suffices.
example {U : Set ℤ} (hU : U.Infinite) : Irreducible (polynomialToLIP U (C (-2))) := by
  have := hU.to_subtype
  apply irreducible_of_infinite_prime_values
  simpa [Nat.prime_two] using (Set.infinite_univ (α := U))

-- A unit taking the value -1 at the origin is -1 everywhere.
example (u : (lipSubring Set.univ)ˣ) (h : (u : lipSubring Set.univ).val ⟨0, trivial⟩ = -1) :
    u = -1 := by
  obtain rfl | hneg := lipSubring_units_eq Set.infinite_univ u
  · change (1 : ℤ) = -1 at h
    norm_num at h
  · exact hneg

private def nodes (n : ℕ) : Finset ℤ := Finset.Icc (-(n + 2 : ℤ)) (n + 2 : ℤ)

private noncomputable def truncation (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range n, Lagrange.nodal (nodes i) id

private theorem nodes_mono : Monotone nodes := by
  intro m n h x hx
  simp only [nodes, Finset.mem_Icc] at hx ⊢
  omega

private theorem nodes_zero : nodes 0 = {-2, -1, 0, 1, 2} := by decide
private theorem nodes_one : nodes 1 = {-3, -2, -1, 0, 1, 2, 3} := by decide

-- At 3 the first product is 5·4·3·2·1, and every later product vanishes.
private theorem eval_at_three (n : ℕ) (hn : 1 ≤ n) : (truncation n).eval 3 = 120 := by
  have h := eval_sum_range_nodal_eq_of_mem nodes_mono id hn
    (x := 3) (by rw [nodes_one]; simp)
  change (truncation n).eval 3 = (truncation 1).eval 3 at h
  rw [h]
  norm_num [truncation, Finset.sum_range_one, Lagrange.eval_nodal, nodes_zero]

-- At 4 the four products are 720, 7!, 0, and 0, respectively.
private theorem eval_at_four : (truncation 4).eval 4 = 5760 := by
  have h₂ : (Lagrange.nodal (nodes 2) id).eval 4 = 0 :=
    Lagrange.eval_nodal_at_node (v := id) (by norm_num [nodes] : (4 : ℤ) ∈ nodes 2)
  have h₃ : (Lagrange.nodal (nodes 3) id).eval 4 = 0 :=
    Lagrange.eval_nodal_at_node (v := id) (by norm_num [nodes] : (4 : ℤ) ∈ nodes 3)
  rw [truncation, eval_finsetSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h₂, h₃, add_zero, zero_add]
  norm_num [Lagrange.eval_nodal, nodes_zero, nodes_one]

private theorem eval_at_inner_node {x : ℤ} (hx : x ∈ nodes 0) (n : ℕ) :
    (truncation n).eval x = 0 := by
  have h := eval_sum_range_nodal_eq_of_mem nodes_mono id (Nat.zero_le n) hx
  simpa [truncation] using h

-- One integer polynomial interpolates across the two truncation boundaries.
example : ∃ p : ℤ[X], p.eval (-2) = 0 ∧ p.eval 0 = 0 ∧ p.eval 3 = 120 ∧ p.eval 4 = 5760 := by
  exact ⟨truncation 4, eval_at_inner_node (by rw [nodes_zero]; simp) _,
    eval_at_inner_node (by rw [nodes_zero]; simp) _, eval_at_three 4 (by decide), eval_at_four⟩

-- Five zeros would force a degree-at-most-four interpolant to vanish even at 3.
example : ¬ ∃ p : ℤ[X], p.natDegree ≤ 4 ∧
    (∀ x ∈ nodes 0, p.eval x = (truncation 3).eval x) ∧ p.eval 3 = 120 := by
  rintro ⟨p, hp, hnodes, hthree⟩
  have hz := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (nodes 0)
    (fun x hx => (hnodes x hx).trans (eval_at_inner_node hx _)) (by
      rw [nodes_zero]
      simpa using Nat.lt_succ_of_le hp)
  simp [hz] at hthree

-- The growth estimate is strict at both sample points for the exponent 7.
example : |(((truncation 3).eval 3 : ℤ) : ℝ)| < (3 : ℝ) ^ (7 : ℝ) ∧
    |(((truncation 4).eval 4 : ℤ) : ℝ)| < (4 : ℝ) ^ (7 : ℝ) := by
  rw [eval_at_three 3 (by decide), eval_at_four]
  norm_num [Real.rpow_ofNat]

example : ∃ f : lipSubring (Set.univ : Set ℤ), f ∉ (polynomialToLIP Set.univ).range ∧
    ∃ S : Set ℤ, S.Infinite ∧ ∀ x ∈ S,
      |(((f : ↥(Set.univ : Set ℤ) → ℤ) ⟨x, Set.mem_univ x⟩ : ℤ) : ℝ)| <
        |(x : ℝ)| ^ (x.natAbs : ℝ) :=
  exists_lip_univ_not_polynomial_lt_rpow (fun n => (n : ℝ)) tendsto_natCast_atTop_atTop

-- Use X² − 2 on all integers, with a nonmonic relation whose leading coefficient is X.
private noncomputable def quadratic : lipSubring (Set.univ : Set ℤ) :=
  ⟨fun x => (x : ℤ) ^ 2 - 2, mem_lipSubring_iff.mpr fun _ => ⟨X ^ 2 - C 2, by simp⟩⟩

private noncomputable def quadraticRelation : Polynomial ℤ[X] := C X * (X - C (X ^ 2 - C 2))

private theorem quadraticRelation_leadingCoeff : quadraticRelation.leadingCoeff = X := by
  rw [quadraticRelation, leadingCoeff_mul, leadingCoeff_C,
    (monic_X_sub_C _).leadingCoeff, mul_one]

private theorem quadraticRelation_eval :
    quadraticRelation.eval₂ (polynomialToLIP Set.univ) quadratic = 0 := by
  have h : polynomialToLIP Set.univ (X ^ 2 - C 2) = quadratic := by
    apply Subtype.ext
    funext u
    simp [quadratic, polynomialToLIP_apply]
  simp only [quadraticRelation, eval₂_mul, eval₂_sub, eval₂_C, eval₂_X, h, sub_self, mul_zero]

-- The leading term vanishes at zero. Nevertheless the same explicit polynomial represents
-- the function there and at negative inputs, independently of the algebraicity theorem.
example : quadraticRelation.leadingCoeff.eval 0 = 0 ∧
    quadratic.val ⟨0, trivial⟩ = -2 ∧ quadratic.val ⟨-3, trivial⟩ = 7 ∧
    quadratic ∈ (polynomialToLIP Set.univ).range := by
  refine ⟨by simp [quadraticRelation_leadingCoeff], by norm_num [quadratic],
    by norm_num [quadratic], X ^ 2 - C 2, ?_⟩
  apply Subtype.ext
  funext u
  simp [quadratic, polynomialToLIP_apply]

example : quadratic ∈ (polynomialToLIP Set.univ).range := by
  refine mem_range_polynomialToLIP_of_isAlgebraic Set.infinite_univ quadratic
    quadraticRelation ?_ quadraticRelation_eval
  exact leadingCoeff_ne_zero.mp (by rw [quadraticRelation_leadingCoeff]; exact X_ne_zero)
