/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.PrimeAcyclicity
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Tactic

/-! # Tests for prime-field acyclicity -/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.PrimeAcyclicity
open Function

noncomputable section

namespace PrimeAcyclicityTest

local macro "Ab₀" : term => `(AddCommGrpCat.{0})
local macro "Red" : term => `(reducedSingularHomology.{0} Ab₀)

-- One rational summand is not required to vanish. Prime division is unique even in
-- an arbitrarily large product of rational lines.
example (ι : Type) (p : ℕ) (hp : p.Prime) (v : ι → ℚ) : ∃! w, p • w = v :=
  ((PrimeDivision.ratModule_iff _).1 ⟨inferInstance⟩ p hp).existsUnique v

-- In Q/Z every element has a half, but 0 and 1/2 have the same double. This is
-- divisible, not uniquely divisible, so its given addition cannot support rational scalars.
private abbrev Tors := AddCircle (1 : ℚ)
example : Surjective (fun x : Tors => (2 : ℕ) • x) ∧ ¬ Nonempty (Module ℚ Tors) := by
  constructor
  · intro y; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    refine ⟨((r / 2 : ℚ) : Tors), ?_⟩
    change (2 : ℕ) • ((r / 2 : ℚ) : Tors) = (r : Tors)
    rw [← AddCircle.coe_nsmul]; congr 1; rw [nsmul_eq_mul]; ring
  · intro h; have inj := ((PrimeDivision.ratModule_iff Tors).1 h 2 Nat.prime_two).1
    have e : (2 : ℕ) • ((1 / 2 : ℚ) : Tors) = 2 • (0 : Tors) := by
      rw [smul_zero, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      norm_num
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp (inj e)
    simp only [zsmul_eq_mul, mul_one] at hz
    have : (2 : ℤ) * z = 1 := by exact_mod_cast (show (2 : ℚ) * z = 1 by linarith)
    omega

-- Over F₃, the reduced homology of the zero-sphere is nonzero in degree zero alone.
-- Omitting degree zero would misclassify the space as prime-acyclic.
example : (∀ n : ℕ, IsZero (Red (AddCommGrpCat.of (ZMod 3)) (n + 1) (TopCat.sphere 0))) ∧
    ¬ (∀ n : ℕ, Bijective (fun x : Red (AddCommGrpCat.of ℤ) n (TopCat.sphere 0) => 3 • x)) := by
  refine ⟨fun n => isZero_reducedSphereHomology_of_ne _ 0 (n + 1) (by omega), ?_⟩
  intro h; have z := (atPrime_iff (TopCat.sphere 0) 3 (by decide)).2 h 0
  have hc := z.of_iso (reducedSphereHomologyIso (AddCommGrpCat.of (ZMod 3)) 0).symm
  have := AddCommGrpCat.subsingleton_of_isZero hc
  exact (by decide : (0 : ZMod 3) ≠ 1) (Subsingleton.elim ..)

-- The empty space has nonnegative reduced homology zero, even though its ordinary
-- degree-zero augmentation to the point is not an isomorphism.
example : ∀ n : ℕ, Nonempty (Module ℚ (Red (AddCommGrpCat.of ℤ) n (TopCat.of Empty))) := by
  apply (allPrimes_iff _).1; intro p _ n
  exact (IsZero.of_mono (kernel.ι ((singularHomologyAugmentation Ab₀ _ n).app (TopCat.of Empty)))
    ((HomologicalComplex.homologyFunctor Ab₀ (.down ℕ) n).map_isZero
      (isZero_singularChainFunctor_of_isEmpty Ab₀ _ (TopCat.of Empty)))).of_iso
        (reducedSingularHomologyObjIso Ab₀ _ n (TopCat.of Empty))

-- For coefficients of order nine only division by three matters, even if no
-- information is available at two or any other prime.
example (X : TopCat.{0}) (h : ∀ n, Bijective (fun x : Red (AddCommGrpCat.of ℤ) n X => 3 • x))
    (n : ℕ) : IsZero (Red (AddCommGrpCat.of (ZMod 9)) n X) := by
  apply finite_of_primeDivision X (ZMod 9) _ n
  intro p hp hd; rw [Nat.card_zmod] at hd
  have hpow : p ∣ 3 ^ 2 := hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
    (hp.dvd_of_dvd_pow hpow)
  exact h

end PrimeAcyclicityTest
