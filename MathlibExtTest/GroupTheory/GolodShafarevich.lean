/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GolodShafarevich

namespace MathlibExt.GroupTheory.GolodShafarevichWanted.GroupTheory.GolodShafarevichTest

open MathlibExt.GroupTheory.GolodShafarevich MonoidAlgebra

#check @golod_shafarevich_inequality
#check @finrank_relKer_le_finrank_relKerGen_add_finrank_H2
#check @card_mul_add_le
#check @relKer_le_augPowPi_one
#check @exists_ne_one_le_ker_of_ne_top
#check @sq_lt_four_mul_of_recurrence
#check @relKerGen_eq_span_smul

/-- Each `g - 1` lies in the augmentation ideal, and `1` does not. -/
example {k G : Type*} [Field k] [Group G] (g : G) :
    of k G g - 1 ∈ augIdeal k G ∧ (1 : MonoidAlgebra k G) ∉ augIdeal k G :=
  ⟨of_sub_one_mem_augIdeal g, one_notMem_augIdeal⟩

/-- The zeroth term of the augmentation filtration is everything, the first is the
augmentation ideal, and the filtration decreases. -/
example {k G : Type*} [Field k] [Group G] (n : ℕ) :
    augPow k G 0 = ⊤ ∧ augPow k G 1 = augIdeal k G ∧ augPow k G (n + 1) ≤ augPow k G n :=
  ⟨augPow_zero, augPow_one, augPow_succ_le n⟩

/-- The family of all elements of a finite group maps onto the augmentation ideal. -/
example {k G : Type*} [Field k] [Group G] [Fintype G] :
    LinearMap.range (relMap (k := k) (id : G → G)) = augIdeal k G :=
  range_relMap _ (by simp)

/-- `relKerGen g` lies in the kernel of `relMap g` and is the submodule `I K`. -/
example {k G ι : Type*} [CommRing k] [Group G] [Fintype ι] (g : ι → G) :
    relKerGen (k := k) g ≤ relKer g ∧
      relKerGen (k := k) g =
        Submodule.span k {y | ∃ a ∈ augIdeal k G, ∃ x ∈ relKer (k := k) g, y = a • x} :=
  ⟨relKerGen_le g, relKerGen_eq_span_smul g⟩

/-- A generating family maps `Iⁿ k[G]^ι` onto `Iⁿ⁺¹`. -/
example {k G ι : Type*} [CommRing k] [Group G] [Fintype ι] (g : ι → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (n : ℕ) :
    (augPowPi k ι n).map (relMap g) = augPow k G (n + 1) :=
  map_relMap_augPowPi g hg n

/-- The dimension of `Iⁿ k[G]^ι` for a finite group `G`. -/
example {k G ι : Type*} [Field k] [Group G] [Finite G] [Fintype ι] (n : ℕ) :
    Module.finrank k (augPowPi k ι n : Submodule k (ι → MonoidAlgebra k G)) =
      Fintype.card ι * Module.finrank k (augPow k G n) :=
  finrank_augPowPi n

/-- The linear extension of a character `χ` sends `a * (g - 1)` to `ε a * χ g`; on `g - 1` itself
it gives `χ g`. -/
example {k G : Type*} [CommRing k] [Group G] (χ : G →* Multiplicative k) (g : G) :
    charExt χ (of k G g - 1) = Multiplicative.toAdd (χ g) := by
  simpa using charExt_mul_of_sub_one χ 1 g

/-- In `𝔽₂[C₂]` the square of the augmentation ideal vanishes, as `(g - 1)² = g² - 1 = 0`. -/
example : augPow (ZMod 2) (Multiplicative (ZMod 2)) 2 = ⊥ := by
  rw [augPow_succ_eq, pow_one, augIdeal_eq_span, Submodule.span_mul_span, Submodule.span_eq_bot]
  rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  dsimp only
  have h2 : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
  have h2A : (2 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 by decide, map_zero]
  have hof : of (ZMod 2) (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) *
      of (ZMod 2) (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) = 1 := by
    rw [← map_mul, show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 by decide,
      MonoidHom.map_one]
  rcases h2 x with rfl | rfl
  · simp only [MonoidHom.map_one, sub_self, zero_mul]
  rcases h2 y with rfl | rfl
  · simp only [MonoidHom.map_one, sub_self, mul_zero]
  linear_combination
    hof + (1 - of (ZMod 2) (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)) * h2A

/-- The sequence `0, 1, 2, 2, 2, …` satisfies the recurrence with `d = m = 1`, consistent with
`1 ^ 2 < 4 * 1`. -/
example : (1 : ℕ) ^ 2 < 4 * 1 :=
  sq_lt_four_mul_of_recurrence (b := fun n => min n 2) (N := 2) (by simp) (by simp)
    (fun _ => min_le_right _ _) le_rfl (fun n => by omega)

/-- A nontrivial finite `p`-group with the discrete topology has nonzero relation rank:
`H²(Q, 𝔽_p) ≠ 0`. -/
example (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [DiscreteTopology Q] [Finite Q] [Nontrivial Q]
    (hQ : IsPGroup p Q) : 0 < relationRank p Q := by
  have h := golod_shafarevich_inequality p Q hQ inferInstance
  have h0 : (0 : ℝ) ≤ (generatorRank Q : ℝ) ^ 2 := sq_nonneg _
  exact_mod_cast (by linarith : (0 : ℝ) < relationRank p Q)

end MathlibExt.GroupTheory.GolodShafarevichWanted.GroupTheory.GolodShafarevichTest
