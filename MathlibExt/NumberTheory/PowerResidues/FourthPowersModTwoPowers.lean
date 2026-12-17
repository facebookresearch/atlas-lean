/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Fourth powers modulo powers of two

## References

* Keith Conrad, [*Hensel’s lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf), §3, Theorem 3.2, pp. 5–6, and §4, Theorem 4.5, p. 7.
-/

namespace ZMod

/-- **Eight fourth roots above a unit congruent to one modulo sixteen.** For $k\ge4$, the fourth
powers in $(\mathbb Z/2^k\mathbb Z)^\times$ are precisely the classes congruent to $1$ modulo
$16$. Every such class has eight fourth roots; no other unit has one.

Source: K. Conrad, [*Hensel’s lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf),
§3, Theorem 3.2, pp. 5–6, and §4, Theorem 4.5, p. 7, for the unit decomposition and the
square criterion. The finite fourth-power statement is derived using the order of $5$. -/
public theorem card_unit_fourth_powers (n : ℕ) (a : (ZMod (2 ^ (n + 4)))ˣ) :
    let π := unitsMap (show 16 ∣ 2 ^ (n + 4) from pow_dvd_pow 2 (by omega : 4 ≤ n + 4))
    Nat.card {x : (ZMod (2 ^ (n + 4)))ˣ // x ^ 4 = a} = if π a = 1 then 8 else 0 := by
  classical
  let G := (ZMod (2 ^ (n + 4)))ˣ
  let f := powMonoidHom (α := G) 4
  let π := unitsMap (show 16 ∣ 2 ^ (n + 4) from pow_dvd_pow 2 (by omega : 4 ≤ n + 4))
  have hπ : Function.Surjective π := unitsMap_surjective _
  have hc : Nat.card G = 2 ^ n * 8 := by
    rw [Nat.card_eq_fintype_card, card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two]
    simp [pow_add]
  have hk := Subgroup.card_ker_mul_card_range π
  rw [MonoidHom.range_eq_top.mpr hπ, Subgroup.card_top, hc] at hk
  have h16 : Nat.card (ZMod 16)ˣ = 8 := by rw [Nat.card_eq_fintype_card]; decide
  rw [h16] at hk
  have hk' := Nat.mul_right_cancel (by decide : 0 < 8) hk
  let g : G := unitFive
  have ho : orderOf (g ^ 4) = 2 ^ n := by
    have H : orderOf g = 2^n * 4 := by
      rw [orderOf_unitFive]; simp [show n+4-2 = n+2 by omega, pow_add]
    rw [orderOf_pow_of_dvd (by decide : 4 ≠ 0) (H ▸ dvd_mul_left _ _), H,
      Nat.mul_div_cancel _ (by decide)]
  have hgen : Subgroup.zpowers (g^4) ≤ f.range := Subgroup.zpowers_le_of_mem ⟨g,rfl⟩
  have hr : f.range ≤ π.ker := by
    rintro _ ⟨v,rfl⟩; change π (v^4) = 1; rw [map_pow]
    exact (by decide : ∀ u : (ZMod 16)ˣ, u^4 = 1) _
  have he : f.range = π.ker := Subgroup.eq_of_le_of_card_ge hr (by
    rw [hk', ← ho, ← Nat.card_zpowers]; exact Nat.card_le_card_of_injective _
      (Set.inclusion_injective hgen))
  have hcard : Nat.card f.ker = 8 := by
    rw [← Subgroup.index_range, he, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hπ,
      Subgroup.card_top, h16]
  dsimp only
  by_cases ha : π a = 1
  · rw [ite_eq_left ha]
    obtain ⟨x,hx⟩ : a ∈ f.range := he ▸ ha
    change Nat.card (f ⁻¹' {a}) = 8
    rw [← hx, Nat.card_congr (f.fiberEquivKer x), hcard]
  · rw [ite_eq_right ha]
    have : IsEmpty {x : G // x^4=a} := ⟨fun x ↦ ha (hr ⟨x.1,x.2⟩)⟩
    exact Nat.card_of_isEmpty

end ZMod
