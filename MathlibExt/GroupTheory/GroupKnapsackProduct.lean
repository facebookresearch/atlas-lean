/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupKnapsack
public import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Group knapsack in direct products

Pairing bases positionwise forces the two coordinates to use the same exponent assignment.
To combine independent instances instead, place each in its own block of bases and pad the
other coordinate of that block with identities. Neither construction reorders any factors.
-/

@[expose] public section

namespace GroupKnapsack

variable {G H : Type*} [Group G] [Group H] {n m : ℕ}

private theorem fst_pair (g : G) (h : H) : MonoidHom.fst G H (g, h) = g := rfl

private theorem snd_pair (g : G) (h : H) : MonoidHom.snd G H (g, h) = h := rfl

private theorem castLE_add_eq_castAdd (i : Fin n) :
    Fin.castLE (Nat.le_add_right n m) i = Fin.castAdd m i := rfl

private theorem paired_nat_product (g : Fin n → G) (h : Fin n → H) (x : Fin n → ℕ) :
    (List.ofFn fun i => (g i, h i) ^ x i).prod =
      ((List.ofFn fun i => g i ^ x i).prod, (List.ofFn fun i => h i ^ x i).prod) := by
  apply Prod.ext
  · change MonoidHom.fst G H (List.ofFn fun i => (g i, h i) ^ x i).prod = _
    simp only [map_list_prod, List.map_ofFn, Function.comp_def, map_pow, fst_pair]
  · change MonoidHom.snd G H (List.ofFn fun i => (g i, h i) ^ x i).prod = _
    simp only [map_list_prod, List.map_ofFn, Function.comp_def, map_pow, snd_pair]

private theorem paired_int_product (g : Fin n → G) (h : Fin n → H) (x : Fin n → ℤ) :
    (List.ofFn fun i => (g i, h i) ^ x i).prod =
      ((List.ofFn fun i => g i ^ x i).prod, (List.ofFn fun i => h i ^ x i).prod) := by
  apply Prod.ext
  · change MonoidHom.fst G H (List.ofFn fun i => (g i, h i) ^ x i).prod = _
    simp only [map_list_prod, List.map_ofFn, Function.comp_def, map_zpow, fst_pair]
  · change MonoidHom.snd G H (List.ofFn fun i => (g i, h i) ^ x i).prod = _
    simp only [map_list_prod, List.map_ofFn, Function.comp_def, map_zpow, snd_pair]

/-- A positionwise product instance over natural exponents is solvable exactly when a single
assignment satisfies both coordinate targets. -/
theorem natSolvable_prod_iff (g : Fin n → G) (h : Fin n → H) (a : G) (b : H) :
    NatSolvable (fun i => (g i, h i)) (a, b) ↔
      ∃ x : Fin n → ℕ,
        (List.ofFn fun i => g i ^ x i).prod = a ∧ (List.ofFn fun i => h i ^ x i).prod = b := by
  simp only [NatSolvable, paired_nat_product, Prod.mk.injEq]

/-- The same shared-assignment characterization holds for integer exponents. -/
theorem intSolvable_prod_iff (g : Fin n → G) (h : Fin n → H) (a : G) (b : H) :
    IntSolvable (fun i => (g i, h i)) (a, b) ↔
      ∃ x : Fin n → ℤ,
        (List.ofFn fun i => g i ^ x i).prod = a ∧ (List.ofFn fun i => h i ^ x i).prod = b := by
  simp only [IntSolvable, paired_int_product, Prod.mk.injEq]

/-- Put the left bases in the first block with right identities, and the right bases in the
second block with left identities. -/
def blockProductBases (g : Fin n → G) (h : Fin m → H) : Fin (n + m) → G × H :=
  fun i => (Fin.addCases g (fun _ => 1) i, Fin.addCases (fun _ => 1) h i)

/-- The identity-padded blocks make the coordinate witnesses independent. This works at
unequal arities, including when either block is empty. -/
theorem natSolvable_blockProduct_iff (g : Fin n → G) (h : Fin m → H) (a : G) (b : H) :
    NatSolvable (blockProductBases g h) (a, b) ↔ NatSolvable g a ∧ NatSolvable h b := by
  unfold blockProductBases
  rw [natSolvable_prod_iff]
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨⟨fun i => x (Fin.castAdd m i), ?_⟩, ⟨fun i => x (Fin.natAdd n i), ?_⟩⟩
    · simpa only [List.ofFn_add, castLE_add_eq_castAdd, Fin.addCases_left, Fin.addCases_right,
        one_pow,
        List.ofFn_const, List.prod_replicate, List.prod_append, mul_one] using hx
    · simpa only [List.ofFn_add, castLE_add_eq_castAdd, Fin.addCases_left, Fin.addCases_right,
        one_pow,
        List.ofFn_const, List.prod_replicate, List.prod_append, one_mul] using hy
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨Fin.addCases x y, ?_, ?_⟩
    · simpa only [List.ofFn_add, castLE_add_eq_castAdd, Fin.addCases_left, Fin.addCases_right,
        one_pow,
        List.ofFn_const, List.prod_replicate, List.prod_append, mul_one] using hx
    · simpa only [List.ofFn_add, castLE_add_eq_castAdd, Fin.addCases_left, Fin.addCases_right,
        one_pow,
        List.ofFn_const, List.prod_replicate, List.prod_append, one_mul] using hy

end GroupKnapsack
