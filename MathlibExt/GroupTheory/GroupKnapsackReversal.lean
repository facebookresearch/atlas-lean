/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupKnapsack
import Mathlib.Algebra.Group.Basic

/-!
# Reversal duality for ordered group knapsack

Inversion reverses the order of multiplication. Reverse the base positions, invert each base,
and reverse the exponent assignment to invert the value of a knapsack product. For an
exponent equation, instead reverse the list of factors and invert each factor, keeping the
assignment on the named variables unchanged. These transformations do not use commutativity.
-/

@[expose] public section

namespace GroupKnapsack

variable {G : Type*} [Group G] {n : ℕ} {ι : Type*}

private theorem prod_reverse_map_inv (l : List G) :
    (l.reverse.map Inv.inv).prod = l.prod⁻¹ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ih, mul_inv_rev]

private theorem ofFn_rev {A : Type*} (f : Fin n → A) :
    (List.ofFn fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev, List.length_ofFn]
  omega

private theorem ofFn_rev_map {A B : Type*} (f : Fin n → A) (g : A → B) :
    (List.ofFn fun i => g (f i.rev)) = (List.ofFn f).reverse.map g := by
  rw [← ofFn_rev f, List.map_ofFn]
  rfl

/-- Reverse the indexed positions and invert each base. -/
def reverseInverseBases (bases : Fin n → G) (i : Fin n) : G := (bases i.rev)⁻¹

/-- Reversing and inverting the bases twice recovers the original indexed bases. -/
@[simp] theorem reverseInverseBases_reverseInverseBases (bases : Fin n → G) :
    reverseInverseBases (reverseInverseBases bases) = bases := by
  funext i
  simp only [reverseInverseBases, Fin.rev_rev, inv_inv]

/-- Reversing the exponents together with the positions of the inverse bases inverts the
ordered product of natural powers. -/
theorem prod_pow_reverseInverseBases (bases : Fin n → G) (x : Fin n → ℕ) :
    (List.ofFn fun i => reverseInverseBases bases i ^ x i.rev).prod =
      (List.ofFn fun i => bases i ^ x i).prod⁻¹ := by
  simp only [reverseInverseBases, inv_pow]
  rw [ofFn_rev_map (fun i => bases i ^ x i) Inv.inv, prod_reverse_map_inv]

/-- The same ordered-product identity holds with integer powers. -/
theorem prod_zpow_reverseInverseBases (bases : Fin n → G) (x : Fin n → ℤ) :
    (List.ofFn fun i => reverseInverseBases bases i ^ x i.rev).prod =
      (List.ofFn fun i => bases i ^ x i).prod⁻¹ := by
  simp only [reverseInverseBases, inv_zpow]
  rw [ofFn_rev_map (fun i => bases i ^ x i) Inv.inv, prod_reverse_map_inv]

/-- The reversed inverse bases reach the inverse target exactly when the original bases
reach the original target with natural exponents. -/
theorem natSolvable_reverseInverse_iff (bases : Fin n → G) (target : G) :
    NatSolvable (reverseInverseBases bases) target⁻¹ ↔ NatSolvable bases target := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i => x i.rev, inv_inj.mp ?_⟩
    rw [← prod_pow_reverseInverseBases bases (fun i => x i.rev)]
    simpa only [Fin.rev_rev] using hx
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x i.rev, (prod_pow_reverseInverseBases bases x).trans (congrArg Inv.inv hx)⟩

/-- The same equivalence holds for integer-exponent solvability. -/
theorem intSolvable_reverseInverse_iff (bases : Fin n → G) (target : G) :
    IntSolvable (reverseInverseBases bases) target⁻¹ ↔ IntSolvable bases target := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i => x i.rev, inv_inj.mp ?_⟩
    rw [← prod_zpow_reverseInverseBases bases (fun i => x i.rev)]
    simpa only [Fin.rev_rev] using hx
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x i.rev, (prod_zpow_reverseInverseBases bases x).trans (congrArg Inv.inv hx)⟩

/-- Invert a constant or a powered base, preserving the variable name. -/
def ExponentFactor.inverted : ExponentFactor G ι → ExponentFactor G ι
  | .const a => .const a⁻¹
  | .pow a i => .pow a⁻¹ i

/-- The inverted factor evaluates to the inverse under the same assignment. -/
@[simp] theorem ExponentFactor.eval_inverted (x : ι → ℕ) (factor : ExponentFactor G ι) :
    factor.inverted.eval x = (factor.eval x)⁻¹ := by
  cases factor <;> simp only [ExponentFactor.inverted, ExponentFactor.eval, inv_pow]

/-- Reverse an equation and invert each of its factors. -/
def reverseInverseEquation (equation : List (ExponentFactor G ι)) : List (ExponentFactor G ι) :=
  equation.reverse.map ExponentFactor.inverted

/-- The transformed equation evaluates to the inverse of the original ordered product. -/
theorem prod_eval_reverseInverseEquation (x : ι → ℕ) (equation : List (ExponentFactor G ι)) :
    ((reverseInverseEquation equation).map (ExponentFactor.eval x)).prod =
      (equation.map (ExponentFactor.eval x)).prod⁻¹ := by
  rw [← prod_reverse_map_inv, ← List.map_reverse]
  simp only [reverseInverseEquation, List.map_map, Function.comp_def, ExponentFactor.eval_inverted]

/-- Reversing and inverting every equation preserves satisfaction under the same assignment. -/
theorem satisfies_reverseInverseEquations_iff (equations : List (List (ExponentFactor G ι)))
    (x : ι → ℕ) :
    (∀ e ∈ equations.map reverseInverseEquation, (e.map (ExponentFactor.eval x)).prod = 1) ↔
      ∀ e ∈ equations, (e.map (ExponentFactor.eval x)).prod = 1 := by
  constructor
  · intro h e he
    apply inv_eq_one.mp
    rw [← prod_eval_reverseInverseEquation]
    exact h _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  · intro h e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    rw [prod_eval_reverseInverseEquation]
    exact inv_eq_one.mpr (h e' he')

/-- Reversing and inverting every equation preserves solvability of the whole system. -/
theorem exponentSystemSolvable_reverseInverse_iff (equations : List (List (ExponentFactor G ι))) :
    ExponentSystemSolvable (equations.map reverseInverseEquation) ↔
      ExponentSystemSolvable equations :=
  exists_congr (satisfies_reverseInverseEquations_iff equations)

end GroupKnapsack
