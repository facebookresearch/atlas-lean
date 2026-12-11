/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Subgroups of the units modulo 49

Reduce subgroup equality to the gcd of an exponent with the order of the distinguished
primitive root. Its eight divisors serve as nonredundant labels for the subgroups.
-/

namespace MathlibExt.NumberTheory

/-- **The units modulo 49 have eight subgroups, indexed by the divisors of 42.**
They are the groups $\langle3^d\rangle$ for $d\mid42$, since $3$ generates; in particular
$\langle3^{12}\rangle=\langle3^6\rangle$ and $\langle6\rangle=\langle3^3\rangle$.

Source: Keith Conrad, *Subgroups of cyclic groups*, Example 3.13, p. 6,
<https://kconrad.math.uconn.edu/blurbs/grouptheory/cyclicgp.pdf>.
The generator and order checks are derived here. -/
public theorem subgroups_of_units_mod_forty_nine :
    let g := ZMod.unitOfCoprime (n := 49) 3 (by decide)
    let six := ZMod.unitOfCoprime (n := 49) 6 (by decide)
    let labels : Finset ℕ := {1,2,3,6,7,14,21,42}
    orderOf g = 42 ∧ Subgroup.zpowers g = ⊤ ∧
      (∀ H : Subgroup (ZMod 49)ˣ, ∃! d : ℕ, d ∈ labels ∧ H = Subgroup.zpowers (g^d)) ∧
      Subgroup.zpowers (g^12) = Subgroup.zpowers (g^6) ∧
      orderOf six = 14 ∧ Subgroup.zpowers six = Subgroup.zpowers (g^3) := by
  classical
  intro g six labels
  have order : orderOf g = 42 := by
    apply (orderOf_eq_iff (by decide)).mpr
    refine ⟨by decide,fun i hi pos ↦ ?_⟩; interval_cases i <;> decide
  have full : Subgroup.zpowers g = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers,order,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]; decide
  have eq (i j : ℤ) := Subgroup.zpowers_eq_zpowers_iff' g i j
  simp_rw [order] at eq
  have labs : labels = Nat.divisors 42 := by decide
  refine ⟨order, full, ?_, ?_, ?_, ?_⟩
  · intro H; obtain ⟨i, rfl⟩ := Subgroup.exists_zpowers_eq_of_zpowers_eq_top full H
    let d := i.gcd 42
    have dvd : d ∣ 42 := Int.gcd_dvd_natAbs_right ..
    have rep : Subgroup.zpowers (g^i) = Subgroup.zpowers (g^d) := by
      rw [← zpow_natCast,eq,Int.gcd_natCast_natCast,Nat.gcd_eq_left dvd]; rfl
    refine ⟨d,⟨labs ▸ Nat.mem_divisors.mpr ⟨dvd,by decide⟩,rep⟩,?_⟩
    rintro j ⟨mem,e⟩; rw [labs,Nat.mem_divisors] at mem
    rw [← zpow_natCast,eq,Int.gcd_natCast_natCast,Nat.gcd_eq_left mem.1] at e; exact e.symm
  · exact (eq 12 6).mpr (by decide)
  · have h : six = g^27 := by decide
    rw [h,orderOf_pow,order]; decide
  · have h : six = g^27 := by decide
    rw [h]; exact (eq 27 3).mpr (by decide)

end MathlibExt.NumberTheory
