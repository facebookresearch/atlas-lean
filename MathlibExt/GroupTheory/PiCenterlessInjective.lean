/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# Homomorphisms out of powers of a centreless group

Let `K` be a group with trivial centre and let `φ : (ι → K) →* G` be a group homomorphism that is
injective on every coordinate copy `Pi.mulSingle i : K →* (ι → K)`. Then `φ` is injective.

The kernel of `φ` is a normal subgroup meeting every coordinate copy trivially, so it commutes with
every coordinate copy; its elements are therefore central in every coordinate, hence trivial.

## Main results

* `MonoidHom.injective_of_mulSingle_of_center_eq_bot`: injectivity.
* `MonoidHom.card_pi_le_card_of_mulSingle_of_center_eq_bot`: the resulting bound
  `#K ^ #ι ≤ #G` for finite groups.
-/

@[expose] public section

namespace MonoidHom

variable {ι K G : Type*} [DecidableEq ι] [Group K] [Group G]

/-- A homomorphism `φ : (ι → K) →* G` that is injective on each coordinate copy of a group `K`
with trivial centre is injective. -/
theorem injective_of_mulSingle_of_center_eq_bot (φ : (ι → K) →* G)
    (hcoord : ∀ (i : ι) (x : K), φ (Pi.mulSingle i x) = 1 → x = 1)
    (hcenter : Subgroup.center K = ⊥) :
    Function.Injective φ := by
  have hcenter' : ∀ x : K, (∀ y : K, x * y = y * x) → x = 1 := fun x hx =>
    (Subgroup.mem_bot).mp (hcenter ▸ Subgroup.mem_center_iff.mpr fun y => (hx y).symm)
  have hker : ∀ x : ι → K, φ x = 1 → x = 1 := by
    intro x hx
    funext i
    change x i = 1
    apply hcenter' (x i)
    intro y
    let s : ι → K := Pi.mulSingle i y
    have himage : φ (x * s) = φ (s * x) := by
      simp [hx]
    have hz : φ ((x * s) * (s * x)⁻¹) = 1 := by
      rw [map_mul, map_inv, himage]
      simp
    have heq : (x * s) * (s * x)⁻¹ = Pi.mulSingle i ((x i * y) * (y * x i)⁻¹) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [s]
      · simp [s, hji]
    have hd : (x i * y) * (y * x i)⁻¹ = 1 := by
      apply hcoord i
      rw [← heq]
      exact hz
    exact mul_inv_eq_one.mp hd
  intro x z hxz
  apply mul_inv_eq_one.mp
  apply hker
  rw [map_mul, map_inv, hxz, mul_inv_cancel]

/-- For finite groups, a homomorphism `(ι → K) →* G` that is injective on each coordinate copy of a
group `K` with trivial centre gives `#(ι → K) ≤ #G`. -/
theorem card_pi_le_card_of_mulSingle_of_center_eq_bot [Fintype ι] [Fintype K] [Fintype G]
    (φ : (ι → K) →* G) (hcoord : ∀ (i : ι) (x : K), φ (Pi.mulSingle i x) = 1 → x = 1)
    (hcenter : Subgroup.center K = ⊥) :
    Fintype.card (ι → K) ≤ Fintype.card G :=
  Fintype.card_le_of_injective φ (φ.injective_of_mulSingle_of_center_eq_bot hcoord hcenter)

end MonoidHom
