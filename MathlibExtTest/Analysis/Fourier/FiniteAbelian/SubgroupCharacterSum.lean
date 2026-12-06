/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.FiniteAbelian.SubgroupCharacterSum

/-!
# Tests for character sums over product subgroups

On `ℤ₂ × ℤ₄`, with the product subgroup `K = ℤ₂ × {0, 2}`:

* for `ℓ = (0, 2)`, every term of both per-factor sums is `1`, since `2 · 2 = 0` in `ℤ₄`, so the
  condition holds factorwise, and the theorem gives `∑_{h ∈ K} ∏ᵢ e^{2πi ℓᵢ hᵢ / nᵢ} = |K|`;
* for `ℓ = (1, 0)`, the first per-factor sum is `1 + e^{πi}`, which is not `|ℤ₂| = 2` as
  `e^{πi} ≠ 1`, so the theorem shows that the sum over `K` is not `|K|`.

The statements are written out in full, with the theorem's file-local decidability instance on
`AddSubgroup.pi` made a local instance here too.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Fourier.FiniteAbelian.SubgroupCharacterSum

open MathlibExt.Analysis.Fourier.FiniteAbelian.SubgroupCharacterSum

attribute [local instance] instDecidablePredMemPiUniv

/-- The moduli `2` and `4`. -/
abbrev n : Fin 2 → ℕ := ![2, 4]

instance (i : Fin 2) : NeZero (n i) := ⟨by fin_cases i <;> simp⟩

/-- The subgroups `K₀ = ℤ₂` and `K₁ = {0, 2} ≤ ℤ₄`. -/
def K : ∀ i : Fin 2, AddSubgroup (ZMod (n i))
  | 0 => ⊤
  | 1 => AddSubgroup.zmultiples (2 : ZMod 4)

noncomputable instance (i : Fin 2) : DecidablePred (· ∈ K i) := Classical.decPred _

/-- `ℓ = (0, 2)`: trivial on `K` though not on `ℤ₂ × ℤ₄`. -/
def ℓOn : ∀ i : Fin 2, ZMod (n i)
  | 0 => 0
  | 1 => 2

/-- `ℓ = (1, 0)`: not trivial on `K₀ = ℤ₂`. -/
def ℓOff : ∀ i : Fin 2, ZMod (n i)
  | 0 => 1
  | 1 => 0

/-- `ℓ = (0, 2)` kills every element of `K`: `0 · h = 0` in `ℤ₂`, and `2 · 2k = 4k = 0` in `ℤ₄`. -/
theorem ℓOn_mul_eq_zero (i : Fin 2) (h : K i) : ℓOn i * (h : ZMod (n i)) = 0 := by
  fin_cases i
  · exact zero_mul _
  · obtain ⟨h, hh⟩ := h
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
    change (2 : ZMod 4) * (k • (2 : ZMod 4)) = 0
    rw [zsmul_eq_mul, mul_left_comm, show (2 : ZMod 4) * 2 = 0 by decide, mul_zero]

/-- The condition holds factorwise for `ℓ = (0, 2)`, so the theorem gives it over `K`. -/
theorem sum_pi_ℓOn_eq_card :
    (∑ h : ↥(AddSubgroup.pi Set.univ K), ∏ i, ZMod.stdAddChar (ℓOn i * (h : ∀ i, ZMod (n i)) i))
      = Fintype.card ↥(AddSubgroup.pi Set.univ K) := by
  refine (sum_pi_subgroup_zmod_eq_natCard_iff K ℓOn).mpr fun i => ?_
  simp [ℓOn_mul_eq_zero]

/-- For `ℓ = (1, 0)` the first per-factor sum is `1 + e^{πi} ≠ 2`, so by the theorem the sum
over `K` is not `|K|`. -/
theorem sum_pi_ℓOff_ne_card :
    (∑ h : ↥(AddSubgroup.pi Set.univ K), ∏ i, ZMod.stdAddChar (ℓOff i * (h : ∀ i, ZMod (n i)) i))
      ≠ Fintype.card ↥(AddSubgroup.pi Set.univ K) := by
  rw [Ne, sum_pi_subgroup_zmod_eq_natCard_iff K ℓOff]
  intro h
  -- `K₀` is all of `ℤ₂`.
  let e : ↥(K 0) ≃ ZMod 2 := Equiv.subtypeUnivEquiv fun x => AddSubgroup.mem_top x
  have h0 := h 0
  rw [Fintype.sum_equiv e (fun x : ↥(K 0) => ZMod.stdAddChar (ℓOff 0 * (x : ZMod (n 0))))
      (fun x : ZMod 2 => ZMod.stdAddChar ((1 : ZMod 2) * x)) fun _ => rfl,
    Fintype.card_congr e, ZMod.card, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide)] at h0
  -- So `1 + e^{πi} = 2`, that is `e^{πi} = 1 = e^0`, which would make `1 = 0` in `ℤ₂`.
  have h1 : ZMod.stdAddChar (1 : ZMod 2) = ZMod.stdAddChar (0 : ZMod 2) := by
    rw [AddChar.map_zero_eq_one]
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, Nat.cast_ofNat] at h0
    linear_combination h0
  exact absurd (ZMod.injective_stdAddChar h1) (by decide)

#print axioms ℓOn_mul_eq_zero
#print axioms sum_pi_ℓOn_eq_card
#print axioms sum_pi_ℓOff_ne_card
#print axioms sum_pi_subgroup_zmod_eq_natCard_iff

end MathlibExtTest.Analysis.Fourier.FiniteAbelian.SubgroupCharacterSum
