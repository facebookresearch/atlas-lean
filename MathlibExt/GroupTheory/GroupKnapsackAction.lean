/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupKnapsack
public import Mathlib.Algebra.Group.Action.Basic

/-!
# Group knapsack observed through a group action

An ordered product of powers can be observed by its action on a chosen point. It has the
same effect as a target if and only if multiplying the product by the inverse target on the
left fixes that point. If the only element fixing the point is the identity, the observed
reachability is equivalent to equality with the target, for both kinds of exponents.
-/

@[expose] public section

namespace GroupKnapsack

variable {G P : Type*} [Group G] [MulAction G P] {n : ℕ}

/-- Some ordered product of natural powers sends `start` to `finish`. -/
def NatActionReachable (bases : Fin n → G) (start finish : P) : Prop :=
  ∃ x : Fin n → ℕ, (List.ofFn fun i => bases i ^ x i).prod • start = finish

/-- Some ordered product of integer powers sends `start` to `finish`. -/
def IntActionReachable (bases : Fin n → G) (start finish : P) : Prop :=
  ∃ x : Fin n → ℤ, (List.ofFn fun i => bases i ^ x i).prod • start = finish

private theorem smul_target_iff (a target : G) (p : P) :
    a • p = target • p ↔ (target⁻¹ * a) • p = p := by
  rw [mul_smul]
  constructor
  · intro h
    rw [h, inv_smul_smul]
  · intro h
    simpa only [smul_inv_smul] using congrArg (fun q : P => target • q) h

/-- The natural-exponent action reaches the target point exactly when an ordered
product differs from the target by a right factor that fixes the starting point. -/
theorem natActionReachable_iff_fixes (bases : Fin n → G) (target : G) (p : P) :
    NatActionReachable bases p (target • p) ↔
      ∃ x : Fin n → ℕ, (target⁻¹ * (List.ofFn fun i => bases i ^ x i).prod) • p = p :=
  exists_congr fun _ => smul_target_iff _ target p

/-- The same stabilizer criterion holds for integer exponents. -/
theorem intActionReachable_iff_fixes (bases : Fin n → G) (target : G) (p : P) :
    IntActionReachable bases p (target • p) ↔
      ∃ x : Fin n → ℤ, (target⁻¹ * (List.ofFn fun i => bases i ^ x i).prod) • p = p :=
  exists_congr fun _ => smul_target_iff _ target p

/-- A natural-exponent solution reaches the target's action on any starting point. -/
theorem NatSolvable.actionReachable {bases : Fin n → G} {target : G}
    (h : NatSolvable bases target) (p : P) : NatActionReachable bases p (target • p) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, congrArg (fun a : G => a • p) hx⟩

/-- An integer-exponent solution reaches the target's action on any starting point. -/
theorem IntSolvable.actionReachable {bases : Fin n → G} {target : G}
    (h : IntSolvable bases target) (p : P) : IntActionReachable bases p (target • p) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, congrArg (fun a : G => a • p) hx⟩

/-- A point with trivial stabilizer detects natural-exponent solvability. -/
theorem natActionReachable_target_iff (bases : Fin n → G) (target : G) (p : P)
    (hfree : ∀ a : G, a • p = p → a = 1) :
    NatActionReachable bases p (target • p) ↔ NatSolvable bases target := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (natActionReachable_iff_fixes bases target p).mp h
    exact ⟨x, (inv_mul_eq_one.mp (hfree _ hx)).symm⟩
  · exact fun h => h.actionReachable p

/-- A point with trivial stabilizer detects integer-exponent solvability. -/
theorem intActionReachable_target_iff (bases : Fin n → G) (target : G) (p : P)
    (hfree : ∀ a : G, a • p = p → a = 1) :
    IntActionReachable bases p (target • p) ↔ IntSolvable bases target := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (intActionReachable_iff_fixes bases target p).mp h
    exact ⟨x, (inv_mul_eq_one.mp (hfree _ hx)).symm⟩
  · exact fun h => h.actionReachable p

end GroupKnapsack
