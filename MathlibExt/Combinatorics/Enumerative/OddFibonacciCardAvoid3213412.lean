/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Avoid2313124
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FinCases

/-!
# Permutations avoiding 321 and 3412

For `n ≥ 1`, the permutations of `Fin n` with neither a `321` nor a `3412`
subsequence are counted by the Fibonacci number `F_{2n-1}`. Deleting the maximum
splits the count by its position: with the maximum away from the final slot, the
entries before it together with the entry right after it take the small values
and form a smaller avoider, while the tail is forced increasing.

## References

* Juan B. Gil, Felix H. Xu, and William Y. Zhu, *Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
  Permutations*, INTEGERS 25 (2025), Article A79, pp. 1–19, Proposition 7.
* The maximum-insertion equivalence follows the one for the `(321, 4123)` count in
  `MathlibExt.Combinatorics.Enumerative.Avoid3214123`, which adapts the use of
  `Equiv.Perm.decomposeFin'Symm` to insert the minimum in
  `MathlibExt.Combinatorics.Enumerative.PartitionDiamondsEulerMahonian`
  (`insertMin` and `value_at_slot`).
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

open Equiv.Perm

private theorem hasPattern_pat3412_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    HasPattern σ pat3412 ↔
      ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ σ c < σ d ∧ σ d < σ a ∧ σ a < σ b := by
  rw [hasPattern_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨e, h⟩
    exact ⟨e 0, e 1, e 2, e 3, e.strictMono (by decide), e.strictMono (by decide),
      e.strictMono (by decide), (h 2 3).2 (by decide), (h 3 0).2 (by decide),
      (h 0 1).2 (by decide)⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hcd', hda, hab'⟩
    have he : StrictMono (![a, b, c, d] : Fin 4 → Fin n) :=
      Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> assumption)
    refine ⟨OrderEmbedding.ofStrictMono _ he, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pat3412] <;> omega

private abbrev IsAvoider {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412

private abbrev Avoiders (n : ℕ) := {σ : Equiv.Perm (Fin n) // IsAvoider σ}

-- Invert to insert a specified value at a specified position, and reverse the values
-- before and after the insertion to switch from inserting zero to inserting the maximum.
private noncomputable def insertMaxEquiv (n : ℕ) :
    Fin (n + 2) × Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin (n + 2)) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.equivCongr (Equiv.refl _) Fin.revPerm).trans
    (Equiv.symmEquiv _ _))).trans <| decomposeFin'.symm.trans <|
    (Equiv.symmEquiv _ _).trans (Equiv.equivCongr (Equiv.refl _) Fin.revPerm)

private theorem insertMax_at {n : ℕ} (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    insertMaxEquiv n (p, τ) p = Fin.last (n + 1) := by
  simp [insertMaxEquiv]

private theorem insertMax_other {n : ℕ} (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : insertMaxEquiv n (p, τ) (p.succAbove i) = (τ i).castSucc := by
  have h := decomposeFin'Symm_symm_succAbove p (τ.trans Fin.revPerm).symm (Fin.rev (τ i))
  simpa [insertMaxEquiv, Equiv.symmEquiv, Fin.rev_succ] using congrArg Fin.rev h

-- A new `321` starts at the maximum, forcing the suffix of `τ` to ascend; a new
-- `3412` takes the maximum second, forcing the entries before it below the tail.
private theorem avoids_insertMax_iff {n : ℕ} (p : Fin (n + 2))
    (τ : Equiv.Perm (Fin (n + 1))) :
    IsAvoider (insertMaxEquiv n (p, τ)) ↔
      IsAvoider τ ∧ (∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → τ i < τ j) ∧
        ∀ a d : Fin (n + 1), a.val < p.val → p.val + 1 ≤ d.val → τ a < τ d := by
  simp only [IsAvoider, hasPattern_pat321_iff, hasPattern_pat3412_iff]
  let σ := insertMaxEquiv n (p, τ)
  have hmax : σ p = Fin.last (n + 1) := insertMax_at p τ
  have hval (i) : σ (p.succAbove i) = (τ i).castSucc := insertMax_other p τ i
  have hlt {i j : Fin (n + 1)} : σ (p.succAbove i) < σ (p.succAbove j) ↔ τ i < τ j := by
    rw [hval, hval, Fin.castSucc_lt_castSucc_iff]
  have hne {i j : Fin (n + 2)} (h : σ i < σ j) : i ≠ p := by
    rintro rfl
    rw [hmax] at h
    exact (not_lt_of_ge (Fin.le_last _)) h
  constructor
  · rintro ⟨h321, h3412⟩
    have hsuffix (i j : Fin (n + 1)) (hi : p.val ≤ i.val) (hij : i < j) : τ i < τ j := by
      refine lt_of_not_ge fun hji => h321 ⟨p, p.succAbove i, p.succAbove j,
        (Fin.lt_succAbove_iff_le_castSucc ..).2 hi, Fin.succAbove_lt_succAbove_iff.2 hij, ?_, ?_⟩
      · exact hlt.2 (lt_of_le_of_ne hji (fun h => hij.ne (τ.injective h.symm)))
      · rw [hval, hmax]
        exact Fin.castSucc_lt_last _
    have hsep (a d : Fin (n + 1)) (ha : a.val < p.val) (hd : p.val + 1 ≤ d.val) :
        τ a < τ d := by
      have hplt : p.val < n + 1 := by have hdi := d.is_lt; omega
      obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1), c.val = p.val := ⟨⟨p.val, hplt⟩, rfl⟩
      refine lt_of_not_ge fun hle => h3412 ⟨p.succAbove a, p, p.succAbove c,
        p.succAbove d, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (Fin.succAbove_lt_iff_castSucc_lt ..).2 ha
      · have hcc : p.val ≤ c.val := by omega
        exact (Fin.lt_succAbove_iff_le_castSucc ..).2 hcc
      · exact Fin.succAbove_lt_succAbove_iff.2 (by rw [Fin.lt_def]; omega)
      · exact hlt.2 (hsuffix c d (by omega) (by rw [Fin.lt_def]; omega))
      · exact hlt.2 (lt_of_le_of_ne hle (fun h => by
          have h2 := congrArg Fin.val (τ.injective h.symm)
          omega))
      · rw [hval, hmax]
        exact Fin.castSucc_lt_last _
    refine ⟨⟨?_, ?_⟩, hsuffix, hsep⟩
    · rintro ⟨a, b, c, hab, hbc, hcb, hba⟩
      exact h321 ⟨p.succAbove a, p.succAbove b, p.succAbove c,
        Fin.succAbove_lt_succAbove_iff.2 hab, Fin.succAbove_lt_succAbove_iff.2 hbc,
        hlt.2 hcb, hlt.2 hba⟩
    · rintro ⟨a, b, c, d, hab, hbc, hcd, hcd', hda, hab'⟩
      exact h3412 ⟨p.succAbove a, p.succAbove b, p.succAbove c, p.succAbove d,
        Fin.succAbove_lt_succAbove_iff.2 hab, Fin.succAbove_lt_succAbove_iff.2 hbc,
        Fin.succAbove_lt_succAbove_iff.2 hcd, hlt.2 hcd', hlt.2 hda, hlt.2 hab'⟩
  · rintro ⟨⟨h321, h3412⟩, hsuffix, hsep⟩
    constructor
    · rintro ⟨a, b, c, hab, hbc, hcb, hba⟩
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (hne hba)
      obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq (hne hcb)
      have hbc := Fin.succAbove_lt_succAbove_iff.1 hbc
      by_cases ha : a = p
      · exact (hlt.1 hcb).not_gt (hsuffix b c
          ((Fin.lt_succAbove_iff_le_castSucc ..).1 (ha ▸ hab)) hbc)
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
        exact h321 ⟨a, b, c, Fin.succAbove_lt_succAbove_iff.1 hab, hbc, hlt.1 hcb, hlt.1 hba⟩
    · rintro ⟨a, b, c, d, hab, hbc, hcd, hcd', hda, hab'⟩
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (hne hab')
      obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq (hne hcd')
      obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq (hne hda)
      have hcdτ := Fin.succAbove_lt_succAbove_iff.1 hcd
      by_cases hb : b = p
      · have ha' : a.val < p.val :=
          (Fin.succAbove_lt_iff_castSucc_lt ..).1 (hb ▸ hab)
        have hle : p ≤ c.castSucc := (Fin.lt_succAbove_iff_le_castSucc ..).1 (hb ▸ hbc)
        have hle' : p.val ≤ c.val := hle
        have hcdv := Fin.lt_def.mp hcdτ
        have hd' : p.val + 1 ≤ d.val := by omega
        exact not_lt_of_gt (hsep a d ha' hd') (hlt.1 hda)
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hb
        exact h3412 ⟨a, b, c, d, Fin.succAbove_lt_succAbove_iff.1 hab,
          Fin.succAbove_lt_succAbove_iff.1 hbc, hcdτ,
          hlt.1 hcd', hlt.1 hda, hlt.1 hab'⟩

private abbrev SlotFiber {n : ℕ} (p : Fin (n + 2)) :=
  {τ : Equiv.Perm (Fin (n + 1)) // IsAvoider (insertMaxEquiv n (p, τ))}

private theorem card_avoiders_eq_sum_slots (n : ℕ) :
    Nat.card (Avoiders (n + 2)) = ∑ p : Fin (n + 2), Nat.card (SlotFiber p) := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr <|
    ((Equiv.subtypeProdEquivSigmaSubtype
      fun p τ => IsAvoider (insertMaxEquiv n (p, τ))).symm.trans
      (insertMaxEquiv n).subtypeEquivOfSubtype).symm

private theorem card_slot_last (n : ℕ) :
    Nat.card (SlotFiber (Fin.last (n + 1))) = Nat.card (Avoiders (n + 1)) := by
  apply Nat.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
  rw [avoids_insertMax_iff]
  refine and_iff_left ⟨?_, ?_⟩
  · intro i j hi hij
    simp only [Fin.val_last] at hi
    exact absurd hi (by have hi' := i.is_lt; omega)
  · intro a d ha hd
    simp only [Fin.val_last] at hd
    exact absurd hd (by have hd' := d.is_lt; omega)

-- A value with `t` smaller values beside it is at least `t`.
private theorem le_of_lt_many {n t : ℕ} {τ : Equiv.Perm (Fin (n + 1))} {x : Fin (n + 1)}
    (e : Fin t ↪ Fin (n + 1)) (h : ∀ k, τ (e k) < τ x) : t ≤ (τ x).val := by
  have hinj : Function.Injective
      (fun k : Fin t => (⟨(τ (e k)).val, Fin.lt_def.mp (h k)⟩ : Fin ((τ x).val))) := by
    intro k₁ k₂ hkk
    have hval := congrArg Fin.val hkk
    exact e.injective (τ.injective (Fin.ext hval))
  have hcard := Nat.card_le_card_of_injective _ hinj
  simpa only [Nat.card_fin] using hcard

-- A value with `t` larger values beside it is at most `n - t`.
private theorem val_le_of_gt_many {n t : ℕ} {τ : Equiv.Perm (Fin (n + 1))} {x : Fin (n + 1)}
    (e : Fin t ↪ Fin (n + 1)) (h : ∀ k, τ x < τ (e k)) : (τ x).val ≤ n - t := by
  have hb (k : Fin t) : n - (τ (e k)).val < n - (τ x).val := by
    have h1 := Fin.lt_def.mp (h k)
    have h2 := (τ (e k)).is_lt
    omega
  have hinj : Function.Injective
      (fun k : Fin t => (⟨n - (τ (e k)).val, hb k⟩ : Fin (n - (τ x).val))) := by
    intro k₁ k₂ hkk
    have hval : n - (τ (e k₁)).val = n - (τ (e k₂)).val := congrArg Fin.val hkk
    have b₁ := (τ (e k₁)).is_lt
    have b₂ := (τ (e k₂)).is_lt
    have heq : (τ (e k₁)).val = (τ (e k₂)).val := by omega
    exact e.injective (τ.injective (Fin.ext heq))
  have hcard := Nat.card_le_card_of_injective _ hinj
  simp only [Nat.card_fin] at hcard
  have hx := (τ x).is_lt
  omega

private def embBelow {n : ℕ} (x : Fin (n + 1)) : Fin (x.val) ↪ Fin (n + 1) :=
  ⟨fun k => ⟨k.val, by have hx := x.is_lt; have hk := k.is_lt; omega⟩, fun k₁ k₂ h => by
    have hvv := congrArg Fin.val h
    have hval : k₁.val = k₂.val := hvv
    exact Fin.ext hval⟩

private def embAbove {n : ℕ} (x : Fin (n + 1)) : Fin (n - x.val) ↪ Fin (n + 1) :=
  ⟨fun k => ⟨x.val + 1 + k.val, by have hx := x.is_lt; have hk := k.is_lt; omega⟩,
    fun k₁ k₂ h => by
      have hval : x.val + 1 + k₁.val = x.val + 1 + k₂.val := congrArg Fin.val h
      have hkk : k₁.val = k₂.val := by omega
      exact Fin.ext hkk⟩

private def embIn {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n) (i : Fin (p.val + 1)) :
    Fin (n + 1) :=
  ⟨i.val, by have hi := i.is_lt; omega⟩

private theorem embIn_val {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n) (i : Fin (p.val + 1)) :
    (embIn hm i).val = i.val := rfl

private theorem embIn_inj {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n) :
    Function.Injective (embIn hm) := by
  intro i j h
  have hval : i.val = j.val := by
    have hvv := congrArg Fin.val h
    rwa [embIn_val, embIn_val] at hvv
  exact Fin.ext hval

-- Past the maximum, every earlier entry lies below: separation before it,
-- monotonicity from it on.
private theorem below_of_mem {n : ℕ} {p : Fin (n + 2)} {τ : Equiv.Perm (Fin (n + 1))}
    (hasc : ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → τ i < τ j)
    (hsep : ∀ a d : Fin (n + 1), a.val < p.val → p.val + 1 ≤ d.val → τ a < τ d)
    (x : Fin (n + 1)) (hx : p.val < x.val) : x.val ≤ (τ x).val := by
  have h : ∀ k, τ (embBelow x k) < τ x := by
    intro k
    by_cases hkk : k.val < p.val
    · exact hsep (embBelow x k) x hkk (by omega)
    · exact hasc (embBelow x k) x (by omega : p.val ≤ k.val) k.is_lt
  exact le_of_lt_many (embBelow x) h

-- From the maximum on, monotonicity bounds each value by its position.
private theorem above_of_mem {n : ℕ} {p : Fin (n + 2)} {τ : Equiv.Perm (Fin (n + 1))}
    (hasc : ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → τ i < τ j)
    (x : Fin (n + 1)) (hx : p.val ≤ x.val) : (τ x).val ≤ x.val := by
  have h : ∀ k, τ x < τ (embAbove x k) := fun k =>
    hasc x (embAbove x k) hx (by omega : x.val < x.val + 1 + k.val)
  have hle := val_le_of_gt_many (embAbove x) h
  have hxn := x.is_lt
  omega

-- The entries before the maximum and the one right after it lie below every
-- later entry, so they take the `p + 1` smallest values.
private theorem restrict_bound {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    {τ : Equiv.Perm (Fin (n + 1))}
    (hasc : ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → τ i < τ j)
    (hsep : ∀ a d : Fin (n + 1), a.val < p.val → p.val + 1 ≤ d.val → τ a < τ d)
    (i : Fin (p.val + 1)) : (τ (embIn hm i)).val ≤ p.val := by
  have hi := i.is_lt
  have hmid : p.val < n + 1 := by omega
  obtain ⟨m, hmval⟩ : ∃ m : Fin (n + 1), m.val = p.val := ⟨⟨p.val, hmid⟩, rfl⟩
  have h : ∀ k, τ (embIn hm i) < τ (embAbove m k) := by
    intro k
    by_cases hkk : i.val < p.val
    · exact hsep (embIn hm i) (embAbove m k) hkk
        (by omega : p.val + 1 ≤ m.val + 1 + k.val)
    · exact hasc (embIn hm i) (embAbove m k) (by omega : p.val ≤ i.val)
        (by omega : i.val < m.val + 1 + k.val)
  have hle := val_le_of_gt_many (embAbove m) h
  rw [hmval] at hle
  omega

private noncomputable def restrictFun {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (τ : Equiv.Perm (Fin (n + 1)))
    (hasc : ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → τ i < τ j)
    (hsep : ∀ a d : Fin (n + 1), a.val < p.val → p.val + 1 ≤ d.val → τ a < τ d) :
    Fin (p.val + 1) → Fin (p.val + 1) :=
  fun i => ⟨(τ (embIn hm i)).val, by have h := restrict_bound hm hasc hsep i; omega⟩

private theorem restrict_inj {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (τ : Equiv.Perm (Fin (n + 1)))
    (hasc : ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → τ i < τ j)
    (hsep : ∀ a d : Fin (n + 1), a.val < p.val → p.val + 1 ≤ d.val → τ a < τ d) :
    Function.Injective (restrictFun hm τ hasc hsep) := by
  intro i j h
  have hvv := congrArg Fin.val h
  have hval : (τ (embIn hm i)).val = (τ (embIn hm j)).val := hvv
  exact embIn_inj hm (τ.injective (Fin.ext hval))

private noncomputable def restrictP {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (τ : Equiv.Perm (Fin (n + 1)))
    (hasc : ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → τ i < τ j)
    (hsep : ∀ a d : Fin (n + 1), a.val < p.val → p.val + 1 ≤ d.val → τ a < τ d) :
    Equiv.Perm (Fin (p.val + 1)) :=
  Equiv.ofBijective (restrictFun hm τ hasc hsep)
    ((restrict_inj hm τ hasc hsep).bijective_of_finite)

private theorem restrictP_val {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (τ : Equiv.Perm (Fin (n + 1)))
    (hasc : ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → τ i < τ j)
    (hsep : ∀ a d : Fin (n + 1), a.val < p.val → p.val + 1 ≤ d.val → τ a < τ d)
    (i : Fin (p.val + 1)) : (restrictP hm τ hasc hsep i).val = (τ (embIn hm i)).val := rfl

private noncomputable def extendFun {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (ρ : Equiv.Perm (Fin (p.val + 1))) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.val ≤ p.val then ⟨(ρ ⟨i.val, Nat.lt_succ_of_le h⟩).val, by
    have hr := (ρ ⟨i.val, Nat.lt_succ_of_le h⟩).is_lt
    omega⟩
  else ⟨i.val, i.is_lt⟩

private theorem extendFun_in {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (ρ : Equiv.Perm (Fin (p.val + 1))) (i : Fin (n + 1)) (h : i.val ≤ p.val) :
    extendFun hm ρ i = ⟨(ρ ⟨i.val, Nat.lt_succ_of_le h⟩).val, by
      have hr := (ρ ⟨i.val, Nat.lt_succ_of_le h⟩).is_lt
      omega⟩ := by
  rw [extendFun]
  exact dite_eq_left h

private theorem extendFun_out {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (ρ : Equiv.Perm (Fin (p.val + 1))) (i : Fin (n + 1)) (h : ¬ i.val ≤ p.val) :
    extendFun hm ρ i = ⟨i.val, i.is_lt⟩ := by
  rw [extendFun]
  exact dite_eq_right h

private theorem extend_inj {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (ρ : Equiv.Perm (Fin (p.val + 1))) : Function.Injective (extendFun hm ρ) := by
  intro i j hij
  by_cases hi : i.val ≤ p.val <;> by_cases hj : j.val ≤ p.val
  · rw [extendFun_in _ _ _ hi, extendFun_in _ _ _ hj] at hij
    have hvv := congrArg Fin.val hij
    have hval : (ρ ⟨i.val, Nat.lt_succ_of_le hi⟩).val =
        (ρ ⟨j.val, Nat.lt_succ_of_le hj⟩).val := hvv
    have hrw := ρ.injective (Fin.ext hval)
    have hvv2 := congrArg Fin.val hrw
    have hval2 : i.val = j.val := hvv2
    exact Fin.ext hval2
  · rw [extendFun_in _ _ _ hi, extendFun_out _ _ _ hj] at hij
    have hval : (ρ ⟨i.val, Nat.lt_succ_of_le hi⟩).val = j.val := congrArg Fin.val hij
    have hr := (ρ ⟨i.val, Nat.lt_succ_of_le hi⟩).is_lt
    omega
  · rw [extendFun_out _ _ _ hi, extendFun_in _ _ _ hj] at hij
    have hval : i.val = (ρ ⟨j.val, Nat.lt_succ_of_le hj⟩).val := congrArg Fin.val hij
    have hr := (ρ ⟨j.val, Nat.lt_succ_of_le hj⟩).is_lt
    omega
  · rw [extendFun_out _ _ _ hi, extendFun_out _ _ _ hj] at hij
    have hval : i.val = j.val := congrArg Fin.val hij
    exact Fin.ext hval

private noncomputable def extendP {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (ρ : Equiv.Perm (Fin (p.val + 1))) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (extendFun hm ρ) ((extend_inj hm ρ).bijective_of_finite)

private theorem extendP_val {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (ρ : Equiv.Perm (Fin (p.val + 1))) (i : Fin (n + 1)) :
    (extendP hm ρ i).val = (extendFun hm ρ i).val := rfl

-- Patterns in the restriction already occur in the larger permutation.
private theorem hasPattern_restrict {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    {τ : Equiv.Perm (Fin (n + 1))}
    (hasc : ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → τ i < τ j)
    (hsep : ∀ a d : Fin (n + 1), a.val < p.val → p.val + 1 ≤ d.val → τ a < τ d)
    {k : ℕ} (π : Fin k → Fin k) :
    HasPattern (restrictP hm τ hasc hsep) π → HasPattern τ π := by
  rintro ⟨e, he, hv⟩
  refine ⟨fun i => embIn hm (e i), fun i j hij => ?_, fun i j => ?_⟩
  · have hval : (e i).val < (e j).val := Fin.lt_def.mp (he i j hij)
    simp only [Fin.lt_def, embIn_val]
    exact hval
  · have hvv := hv i j
    rw [Fin.lt_def] at hvv
    simp only [restrictP_val] at hvv
    rw [Fin.lt_def]
    exact hvv

private theorem restrict_avoids {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    {τ : Equiv.Perm (Fin (n + 1))}
    (hasc : ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → τ i < τ j)
    (hsep : ∀ a d : Fin (n + 1), a.val < p.val → p.val + 1 ≤ d.val → τ a < τ d)
    (hτ : IsAvoider τ) : IsAvoider (restrictP hm τ hasc hsep) :=
  ⟨fun h => hτ.1 (hasPattern_restrict hm hasc hsep _ h),
    fun h => hτ.2 (hasPattern_restrict hm hasc hsep _ h)⟩

-- The extension ascends from the maximum on: small values, then the identity.
private theorem extend_asc {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (ρ : Equiv.Perm (Fin (p.val + 1))) :
    ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → extendP hm ρ i < extendP hm ρ j := by
  intro i j hi hij
  have hj : ¬ j.val ≤ p.val := by have hij' := Fin.lt_def.mp hij; omega
  rw [Fin.lt_def, extendP_val, extendP_val]
  by_cases hii : i.val ≤ p.val
  · rw [extendFun_in _ _ _ hii, extendFun_out _ _ _ hj]
    change (ρ ⟨i.val, Nat.lt_succ_of_le hii⟩).val < j.val
    have hr := (ρ ⟨i.val, Nat.lt_succ_of_le hii⟩).is_lt
    have hij' := Fin.lt_def.mp hij
    omega
  · rw [extendFun_out _ _ _ hii, extendFun_out _ _ _ hj]
    change i.val < j.val
    exact Fin.lt_def.mp hij

-- The extension separates before and after the maximum: small values, then large.
private theorem extend_sep {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (ρ : Equiv.Perm (Fin (p.val + 1))) :
    ∀ a d : Fin (n + 1), a.val < p.val → p.val + 1 ≤ d.val →
      extendP hm ρ a < extendP hm ρ d := by
  intro a d ha hd
  have hai : a.val ≤ p.val := by omega
  have hdo : ¬ d.val ≤ p.val := by omega
  rw [Fin.lt_def, extendP_val, extendP_val, extendFun_in _ _ _ hai, extendFun_out _ _ _ hdo]
  change (ρ ⟨a.val, Nat.lt_succ_of_le hai⟩).val < d.val
  have hr := (ρ ⟨a.val, Nat.lt_succ_of_le hai⟩).is_lt
  omega

-- A pattern in the extension lies in the small values, hence in the smaller avoider.
private theorem extend_avoids {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (ρ : Equiv.Perm (Fin (p.val + 1))) (hρ : IsAvoider ρ) :
    IsAvoider (extendP hm ρ) := by
  simp only [IsAvoider, hasPattern_pat321_iff, hasPattern_pat3412_iff] at hρ ⊢
  constructor
  · rintro ⟨a, b, c, hab, hbc, hcb, hba⟩
    have hc : c.val ≤ p.val := by
      by_contra! hc'
      rw [Fin.lt_def, extendP_val, extendP_val,
        extendFun_out _ _ _ (by omega : ¬ c.val ≤ p.val)] at hcb
      by_cases hb : b.val ≤ p.val
      · rw [extendFun_in _ _ _ hb] at hcb
        change c.val < (ρ ⟨b.val, Nat.lt_succ_of_le hb⟩).val at hcb
        have hr := (ρ ⟨b.val, Nat.lt_succ_of_le hb⟩).is_lt
        omega
      · rw [extendFun_out _ _ _ hb] at hcb
        change c.val < b.val at hcb
        have hbc' := Fin.lt_def.mp hbc
        omega
    have hb : b.val ≤ p.val := by have hbc' := Fin.lt_def.mp hbc; omega
    have ha : a.val ≤ p.val := by have hab' := Fin.lt_def.mp hab; omega
    apply hρ.1
    refine ⟨⟨a.val, Nat.lt_succ_of_le ha⟩, ⟨b.val, Nat.lt_succ_of_le hb⟩,
      ⟨c.val, Nat.lt_succ_of_le hc⟩, ?_, ?_, ?_, ?_⟩
    · exact Fin.lt_def.mpr (Fin.lt_def.mp hab)
    · exact Fin.lt_def.mpr (Fin.lt_def.mp hbc)
    · have hvv := hcb
      rw [Fin.lt_def, extendP_val, extendP_val, extendFun_in _ _ _ hc,
        extendFun_in _ _ _ hb] at hvv
      exact hvv
    · have hvv := hba
      rw [Fin.lt_def, extendP_val, extendP_val, extendFun_in _ _ _ hb,
        extendFun_in _ _ _ ha] at hvv
      exact hvv
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hcd', hda, hab'⟩
    have hd : d.val ≤ p.val := by
      by_contra! hd'
      rw [Fin.lt_def, extendP_val, extendP_val,
        extendFun_out _ _ _ (by omega : ¬ d.val ≤ p.val)] at hda
      by_cases ha : a.val ≤ p.val
      · rw [extendFun_in _ _ _ ha] at hda
        change d.val < (ρ ⟨a.val, Nat.lt_succ_of_le ha⟩).val at hda
        have hr := (ρ ⟨a.val, Nat.lt_succ_of_le ha⟩).is_lt
        omega
      · rw [extendFun_out _ _ _ ha] at hda
        change d.val < a.val at hda
        have had : a.val < d.val := lt_trans (Fin.lt_def.mp hab)
          (lt_trans (Fin.lt_def.mp hbc) (Fin.lt_def.mp hcd))
        omega
    have hc : c.val ≤ p.val := by have hcd' := Fin.lt_def.mp hcd; omega
    have hb : b.val ≤ p.val := by have hbc' := Fin.lt_def.mp hbc; omega
    have ha : a.val ≤ p.val := by have hab' := Fin.lt_def.mp hab; omega
    apply hρ.2
    refine ⟨⟨a.val, Nat.lt_succ_of_le ha⟩, ⟨b.val, Nat.lt_succ_of_le hb⟩,
      ⟨c.val, Nat.lt_succ_of_le hc⟩, ⟨d.val, Nat.lt_succ_of_le hd⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Fin.lt_def.mpr (Fin.lt_def.mp hab)
    · exact Fin.lt_def.mpr (Fin.lt_def.mp hbc)
    · exact Fin.lt_def.mpr (Fin.lt_def.mp hcd)
    · have hvv := hcd'
      rw [Fin.lt_def, extendP_val, extendP_val, extendFun_in _ _ _ hc,
        extendFun_in _ _ _ hd] at hvv
      exact hvv
    · have hvv := hda
      rw [Fin.lt_def, extendP_val, extendP_val, extendFun_in _ _ _ hd,
        extendFun_in _ _ _ ha] at hvv
      exact hvv
    · have hvv := hab'
      rw [Fin.lt_def, extendP_val, extendP_val, extendFun_in _ _ _ ha,
        extendFun_in _ _ _ hb] at hvv
      exact hvv

private theorem extend_mem {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (ρ : Equiv.Perm (Fin (p.val + 1))) (hρ : IsAvoider ρ) :
    IsAvoider (insertMaxEquiv n (p, extendP hm ρ)) :=
  (avoids_insertMax_iff p (extendP hm ρ)).mpr
    ⟨extend_avoids hm ρ hρ, extend_asc hm ρ, extend_sep hm ρ⟩

private noncomputable def slotFwd {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (s : SlotFiber p) : Avoiders (p.val + 1) :=
  ⟨restrictP hm s.val ((avoids_insertMax_iff p s.val).mp s.property).2.1
      ((avoids_insertMax_iff p s.val).mp s.property).2.2,
    restrict_avoids hm _ _ ((avoids_insertMax_iff p s.val).mp s.property).1⟩

private noncomputable def slotBwd {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (r : Avoiders (p.val + 1)) : SlotFiber p :=
  ⟨extendP hm r.val, extend_mem hm r.val r.property⟩

private theorem restrict_extend {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (ρ : Equiv.Perm (Fin (p.val + 1)))
    (hasc : ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → extendP hm ρ i < extendP hm ρ j)
    (hsep : ∀ a d : Fin (n + 1), a.val < p.val → p.val + 1 ≤ d.val →
      extendP hm ρ a < extendP hm ρ d) :
    restrictP hm (extendP hm ρ) hasc hsep = ρ := by
  apply Equiv.ext
  intro i
  have hi : (embIn hm i).val ≤ p.val := by
    rw [embIn_val]
    have hii := i.is_lt
    omega
  have hii : (⟨(embIn hm i).val, Nat.lt_succ_of_le hi⟩ : Fin (p.val + 1)) = i :=
    Fin.ext (by rw [embIn_val])
  apply Fin.ext
  rw [restrictP_val, extendP_val, extendFun_in _ _ _ hi]
  exact congrArg (fun x => (ρ x).val) hii

private theorem extend_restrict {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    {τ : Equiv.Perm (Fin (n + 1))}
    (hasc : ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → τ i < τ j)
    (hsep : ∀ a d : Fin (n + 1), a.val < p.val → p.val + 1 ≤ d.val → τ a < τ d) :
    extendP hm (restrictP hm τ hasc hsep) = τ := by
  apply Equiv.ext
  intro i
  by_cases hi : i.val ≤ p.val
  · have hii : embIn hm ⟨i.val, Nat.lt_succ_of_le hi⟩ = i := Fin.ext (embIn_val hm _)
    apply Fin.ext
    rw [extendP_val, extendFun_in _ _ _ hi, restrictP_val, hii]
  · have hlo : i.val ≤ (τ i).val := below_of_mem hasc hsep i (by omega)
    have hup : (τ i).val ≤ i.val := above_of_mem hasc i (by omega)
    have heq : (τ i).val = i.val := by omega
    apply Fin.ext
    rw [extendP_val, extendFun_out _ _ _ hi]
    change i.val = (τ i).val
    omega

private theorem slotFwdBwd {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (r : Avoiders (p.val + 1)) : slotFwd hm (slotBwd hm r) = r := by
  obtain ⟨ρ, hρ⟩ := r
  exact Subtype.ext (restrict_extend hm _ _ _)

private theorem slotBwdFwd {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n)
    (s : SlotFiber p) : slotBwd hm (slotFwd hm s) = s := by
  obtain ⟨τ, hτ⟩ := s
  exact Subtype.ext (extend_restrict hm _ _)

private noncomputable def slotEquiv {n : ℕ} {p : Fin (n + 2)} (hm : p.val ≤ n) :
    SlotFiber p ≃ Avoiders (p.val + 1) where
  toFun := slotFwd hm
  invFun := slotBwd hm
  left_inv s := slotBwdFwd hm s
  right_inv r := slotFwdBwd hm r

private theorem card_slot_early {n : ℕ} (p : Fin (n + 2)) (hm : p.val ≤ n) :
    Nat.card (SlotFiber p) = Nat.card (Avoiders (p.val + 1)) :=
  Nat.card_congr (slotEquiv hm)

private theorem card_avoiders_eq_sum (n : ℕ) :
    Nat.card (Avoiders (n + 2)) = (∑ k ∈ Finset.range (n + 1),
      Nat.card (Avoiders (k + 1))) + Nat.card (Avoiders (n + 1)) := by
  rw [card_avoiders_eq_sum_slots n, Fin.sum_univ_castSucc, card_slot_last n]
  congr 1
  calc (∑ i : Fin (n + 1), Nat.card (SlotFiber i.castSucc))
      = ∑ i : Fin (n + 1), Nat.card (Avoiders (i.val + 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hm : (i.castSucc).val ≤ n := by
          rw [Fin.val_castSucc]
          have hi := i.is_lt
          omega
        rw [card_slot_early _ hm, Fin.val_castSucc]
    _ = ∑ k ∈ Finset.range (n + 1), Nat.card (Avoiders (k + 1)) :=
        Fin.sum_univ_eq_sum_range (fun k => Nat.card (Avoiders (k + 1))) (n + 1)

private theorem card_avoiders_recurrence (n : ℕ) :
    Nat.card (Avoiders (n + 3)) + Nat.card (Avoiders (n + 1)) =
      3 * Nat.card (Avoiders (n + 2)) := by
  have ha := card_avoiders_eq_sum (n + 1)
  have hb := card_avoiders_eq_sum n
  rw [Finset.sum_range_succ] at ha
  have e1 : n + 1 + 1 = n + 2 := rfl
  have e2 : n + 1 + 2 = n + 3 := rfl
  rw [e1, e2] at ha
  omega

private theorem card_avoiders_small (n : ℕ) (hn : n < 3) : Nat.card (Avoiders n) = n.factorial := by
  have avoids {k : ℕ} (hk : n < k) (σ : Equiv.Perm (Fin n)) (π : Fin k → Fin k) :
      ¬ HasPattern σ π := by
    rw [hasPattern_iff_exists_orderEmbedding]
    rintro ⟨e, -⟩
    have h := Nat.card_le_card_of_injective e e.injective
    simp only [Nat.card_fin] at h
    omega
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun σ => ⟨avoids hn σ _, avoids (by omega) σ _⟩),
    Nat.card_perm, Nat.card_fin]

private theorem card_avoiders_fib (n : ℕ) : Nat.card (Avoiders (n + 1)) = Nat.fib (2 * n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [card_avoiders_small 1 (by decide)]; decide
  | one => rw [card_avoiders_small 2 (by decide)]; decide
  | more n h₁ h₂ =>
    have e₂ : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
    have e₃ : 2 * (n + 2) + 1 = 2 * n + 5 := by omega
    rw [e₂] at h₂
    change Nat.card (Avoiders (n + 2)) = Nat.fib (2 * n + 3) at h₂
    change Nat.card (Avoiders (n + 3)) = Nat.fib (2 * (n + 2) + 1)
    rw [e₃]
    have hr := card_avoiders_recurrence n
    rw [h₁, h₂] at hr
    have hf₂ : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) :=
      Nat.fib_add_two
    have hf₃ : Nat.fib (2 * n + 4) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) :=
      Nat.fib_add_two
    have hf₄ : Nat.fib (2 * n + 5) = Nat.fib (2 * n + 3) + Nat.fib (2 * n + 4) :=
      Nat.fib_add_two
    omega

/-- **$(321, 3412)$-avoiding permutations are counted by odd-indexed Fibonacci numbers.** For
every $n \ge 1$, the number of permutations of $\{0, 1, \dots, n-1\}$ that avoid both patterns
$321$ and $3412$, that is, contain neither of them, is the Fibonacci number $F_{2n-1}$, where
$F_0 = 0$ and $F_1 = 1$.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", Proposition 7. -/
public theorem card_avoid_321_3412 (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412} =
      Nat.fib (2 * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using card_avoiders_fib m

end MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted
