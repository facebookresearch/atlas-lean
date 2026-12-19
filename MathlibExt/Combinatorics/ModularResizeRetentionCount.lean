/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Bucket retention under modular resizing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan analyzes
collision probabilities of static addresses. This model uses one integer ticket for both moduli,
not independent freshly sampled addresses.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ModularResizeRetentionCount
open Finset

/-- **Common-period ticket for a specified pair of residues.** A modular table reuses
one nonnegative integer hash value across a resize. One common period contains all tickets
from zero through one less than the least common multiple. Not every old–new address pair
is possible: reducing both coordinates modulo the gcd must give the same answer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan studies a
static hash address. The correlated old and new tables here are determined by one ticket and two
positive moduli. -/
def cell (m n a b : ℕ) := (range (m.lcm n)).filter (fun t ↦ t%m=a ∧ t%n=b)

/-- **Each compatible address pair occurs exactly once.** For positive table sizes and
valid addresses, the two modular requirements have one common-period solution if the old
and new labels agree modulo the gcd, and none otherwise. Thus their joint distribution is
uniform on compatible pairs rather than necessarily on the Cartesian product.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. The source defines
pairwise uniform hash values for distinct keys. This calculation instead relates the two bucket
addresses of a single key across a resize. -/
theorem pair (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (a : Fin m) (b : Fin n) :
    (cell m n a b).card=if a.val ≡ b.val [MOD m.gcd n] then 1 else 0 := by
  classical
  have ml := Nat.dvd_lcm_left m n; have nl := Nat.dvd_lcm_right m n
  by_cases h : a.val ≡ b.val [MOD m.gcd n]
  · rw [ite_eq_left h]; let z := Nat.chineseRemainder' h; let r := z.val%(m.lcm n)
    have key : r ∈ cell m n a b := by
      obtain ⟨p,q⟩ := z.property
      apply mem_filter.mpr; refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.lcm_pos hm hn)),?_,?_⟩
      · dsimp [r]; rw [Nat.mod_mod_of_dvd _ ml]; exact Eq.trans p (Nat.mod_eq_of_lt a.isLt)
      · dsimp [r]; rw [Nat.mod_mod_of_dvd _ nl]; exact Eq.trans q (Nat.mod_eq_of_lt b.isLt)
    apply card_eq_one.mpr; refine ⟨r,?_⟩; ext t; rw [mem_singleton]; constructor
    · intro hit; have ht := (mem_filter.mp hit).2; have hr := (mem_filter.mp key).2
      have eq : t ≡ r [MOD m.lcm n] :=
        Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨ht.1.trans hr.1.symm,ht.2.trans hr.2.symm⟩
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hit).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp key).1)] using eq
    · rintro rfl; exact key
  · rw [ite_eq_right h,card_eq_zero,cell,filter_eq_empty_iff]; intro t _ eq; apply h
    have u : t ≡ a.val [MOD m] := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt a.isLt] using eq.1
    have v : t ≡ b.val [MOD n] := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt b.isLt] using eq.2
    exact (u.of_dvd (Nat.gcd_dvd_left ..)).symm.trans (v.of_dvd (Nat.gcd_dvd_right ..))

/-- **Best retention when growing the table.** Rename each old bucket by a distinct new
one. A common-period ticket stays in place when its new residue is the name of its old
residue. At most one ticket stays per old bucket. Ordinary label inclusion attains this
bound, and a renaming attains it iff every name agrees with its old residue modulo the gcd.
Divide the count by the least common multiple for a uniform ticket. No distributional
assumption about actual workload keys is needed for the count itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan's
dictionary example assumes a fixed range. This optimal retention and its equality criterion
concern modular resizing. -/
theorem retention (m n : ℕ) (hm : 0 < m) (grow : m ≤ n) (f : Fin m ↪ Fin n) :
    let keep := fun g : Fin m → Fin n ↦ (range (m.lcm n)).filter (fun t ↦
      (g ⟨t%m,Nat.mod_lt _ hm⟩).val=t%n)
    (keep f).card= #{i : Fin m | i.val ≡ (f i).val [MOD m.gcd n]} ∧
      (keep (Fin.castLE grow)).card=m ∧
      ((keep f).card=m ↔ ∀ i,i.val ≡ (f i).val [MOD m.gcd n]) := by
  classical
  intro keep; have hn := hm.trans_le grow
  have count (g : Fin m → Fin n) :
      (keep g).card= #{i : Fin m | i.val ≡ (g i).val [MOD m.gcd n]} := by
    rw [card_filter]; rw [← sum_fiberwise_of_maps_to (s := range (m.lcm n))
      (t := (univ : Finset (Fin m)))
      (g := fun t ↦ (⟨t%m,Nat.mod_lt _ hm⟩ : Fin m)) (fun t _ ↦ mem_univ _)]; rw [card_filter]
    apply sum_congr rfl; intro i _; rw [← pair m n hm hn i (g i),← card_filter]; congr 1
    ext t; simp only [cell,mem_filter]; constructor
    · rintro ⟨⟨ht,e⟩,h₂⟩; exact ⟨ht,congrArg Fin.val e,e ▸ h₂.symm⟩
    · rintro ⟨ht,h₁,h₂⟩; have e : (⟨t%m,Nat.mod_lt _ hm⟩ : Fin m)=i := Fin.ext h₁
      exact ⟨⟨ht,e⟩,e.symm ▸ h₂.symm⟩
  refine ⟨count _,by rw [count]; simp [Nat.ModEq],?_⟩; rw [count]
  have sz : (univ : Finset (Fin m)).card=m := by simp
  conv_lhs => rhs; rw [← sz]
  constructor
  · intro eq i; have all := eq_of_subset_of_card_le (filter_subset ..) eq.ge
    have hi : i ∈ univ.filter (fun k : Fin m ↦ k.val ≡ (f k).val [MOD m.gcd n]) := by
      rw [all]; exact mem_univ _
    exact (mem_filter.mp hi).2
  · intro h; simp [h]

end MathlibExt.Combinatorics.ModularResizeRetentionCount
