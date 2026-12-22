/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupKnapsack
public import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Transporting group knapsack under homomorphisms

Mapping a knapsack instance or an exponent system along a group homomorphism preserves
any solution with exactly the same exponent assignment. An injective homomorphism
also reflects solvability. Ordered products, repeated variables and constants keep
their positions, so these results do not assume commutativity.
-/

@[expose] public section

namespace GroupKnapsack

variable {G H ι : Type*} [Group G] [Group H] {n : ℕ}

private theorem map_natProduct (f : G →* H) (bases : Fin n → G) (x : Fin n → ℕ) :
    f (List.ofFn fun i => bases i ^ x i).prod =
      (List.ofFn fun i => f (bases i) ^ x i).prod := by
  simp only [map_list_prod, List.map_ofFn, Function.comp_def, map_pow]

private theorem map_intProduct (f : G →* H) (bases : Fin n → G) (x : Fin n → ℤ) :
    f (List.ofFn fun i => bases i ^ x i).prod =
      (List.ofFn fun i => f (bases i) ^ x i).prod := by
  simp only [map_list_prod, List.map_ofFn, Function.comp_def, map_zpow]

/-- A homomorphism sends a natural-exponent knapsack solution to a solution with the
same exponents. -/
theorem NatSolvable.map (f : G →* H) {bases : Fin n → G} {target : G}
    (hs : NatSolvable bases target) : NatSolvable (fun i => f (bases i)) (f target) := by
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, (map_natProduct f bases x).symm.trans (congrArg f hx)⟩

/-- An injective homomorphism preserves and reflects solvability of a natural-exponent
knapsack instance. -/
theorem natSolvable_map_iff (f : G →* H) (hf : Function.Injective f)
    (bases : Fin n → G) (target : G) :
    NatSolvable (fun i => f (bases i)) (f target) ↔ NatSolvable bases target := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hf ((map_natProduct f bases x).trans hx)⟩
  · exact NatSolvable.map f

/-- A homomorphism sends an integer-exponent knapsack solution to a solution with the
same exponents, including negative ones. -/
theorem IntSolvable.map (f : G →* H) {bases : Fin n → G} {target : G}
    (hs : IntSolvable bases target) : IntSolvable (fun i => f (bases i)) (f target) := by
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, (map_intProduct f bases x).symm.trans (congrArg f hx)⟩

/-- An injective homomorphism preserves and reflects solvability of an integer-exponent
knapsack instance. -/
theorem intSolvable_map_iff (f : G →* H) (hf : Function.Injective f)
    (bases : Fin n → G) (target : G) :
    IntSolvable (fun i => f (bases i)) (f target) ↔ IntSolvable bases target := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hf ((map_intProduct f bases x).trans hx)⟩
  · exact IntSolvable.map f

/-- Map the constant or powered base of a factor along a homomorphism, leaving the
variable name unchanged. -/
def ExponentFactor.map (f : G →* H) : ExponentFactor G ι → ExponentFactor H ι
  | .const g => .const (f g)
  | .pow g i => .pow (f g) i

/-- Evaluation under a fixed assignment commutes with mapping a factor. -/
@[simp] theorem ExponentFactor.eval_map (f : G →* H) (x : ι → ℕ)
    (a : ExponentFactor G ι) : (a.map f).eval x = f (a.eval x) := by
  cases a with
  | const => rfl
  | pow g i => exact (map_pow f g (x i)).symm

private theorem map_equationProduct (f : G →* H) (x : ι → ℕ)
    (equation : List (ExponentFactor G ι)) :
    f (equation.map (ExponentFactor.eval x)).prod =
      ((equation.map (ExponentFactor.map f)).map (ExponentFactor.eval x)).prod := by
  simp only [map_list_prod, List.map_map, Function.comp_def, ExponentFactor.eval_map]

/-- Mapping every factor along a homomorphism preserves solvability of a finite
exponent system, with a single assignment for all equations. -/
theorem ExponentSystemSolvable.map (f : G →* H)
    {equations : List (List (ExponentFactor G ι))} (hs : ExponentSystemSolvable equations) :
    ExponentSystemSolvable (equations.map (List.map (ExponentFactor.map f))) := by
  obtain ⟨x, hx⟩ := hs
  refine ⟨x, ?_⟩
  intro equation heq
  obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp heq
  rw [← map_equationProduct f x source, hx source hsource, map_one]

/-- An injective homomorphism also reflects solvability of the mapped exponent system. -/
theorem exponentSystemSolvable_map_iff (f : G →* H) (hf : Function.Injective f)
    (equations : List (List (ExponentFactor G ι))) :
    ExponentSystemSolvable (equations.map (List.map (ExponentFactor.map f))) ↔
      ExponentSystemSolvable equations := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    intro equation heq
    apply hf
    rw [map_equationProduct f x equation, map_one]
    exact hx _ (List.mem_map.mpr ⟨equation, heq, rfl⟩)
  · exact ExponentSystemSolvable.map f

end GroupKnapsack
