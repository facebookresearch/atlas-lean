/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Avoid2313124
public import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum

/-!
# Permutations avoiding 321 and 4123

For `n ≥ 1`, the permutations of `Fin n` with neither a `321` nor a `4123`
subsequence are counted by the Fibonacci number `F_{2n-1}`. Deletion of the
maximum partitions the count according to its position in the final three slots. For every
semilength `n`, these permutations are equinumerous with Dyck words of height at most three.
The Dyck-word count groups consecutive steps in pairs, using the two possible even heights
zero and two. The resulting equivalence is by cardinality, not the paper's explicit bijection.

## References

* Juan B. Gil, Felix H. Xu, and William Y. Zhu, *Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
  Permutations*, INTEGERS 25 (2025), Article A79, pp. 1–19, Propositions 1 and 3
  (Proposition 3, pp. 5–6), https://math.colgate.edu/~integers/z79/z79.pdf.
* The journal's explicit bijection (not used here) is adapted from C. Krattenthaler,
  *Permutations with restricted patterns and Dyck paths*, Advances in Applied Mathematics
  27 (2001), 510–530.
* The maximum-insertion equivalence adapts the use of `Equiv.Perm.decomposeFin'Symm`
  to insert the minimum in `MathlibExt.Combinatorics.Enumerative.PartitionDiamondsEulerMahonian`
  (`insertMin` and `value_at_slot`).
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

open Equiv.Perm

private abbrev IsAvoider {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123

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

-- Any occurrence using the new maximum must start with it. A suffix of length at
-- least three either has a descent (giving 321) or supplies a witness of 4123.
private theorem avoids_insertMax_iff {n : ℕ} (p : Fin (n + 2))
    (τ : Equiv.Perm (Fin (n + 1))) :
    IsAvoider (insertMaxEquiv n (p, τ)) ↔
      IsAvoider τ ∧ n + 1 ≤ p.val + 2 ∧
        ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → τ i < τ j := by
  simp only [IsAvoider, hasPattern_pat321_iff, hasPattern_pat4123_iff]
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
  · rintro ⟨h321, h4123⟩
    have hsuffix (i j : Fin (n + 1)) (hi : p.val ≤ i.val) (hij : i < j) : τ i < τ j := by
      refine lt_of_not_ge fun hji => h321 ⟨p, p.succAbove i, p.succAbove j,
        (Fin.lt_succAbove_iff_le_castSucc ..).2 hi, Fin.succAbove_lt_succAbove_iff.2 hij, ?_, ?_⟩
      · exact hlt.2 (lt_of_le_of_ne hji (fun h => hij.ne (τ.injective h.symm)))
      · rw [hval, hmax]
        exact Fin.castSucc_lt_last _
    refine ⟨⟨?_, ?_⟩, ?_, hsuffix⟩
    · rintro ⟨a, b, c, hab, hbc, hcb, hba⟩
      exact h321 ⟨p.succAbove a, p.succAbove b, p.succAbove c,
        Fin.succAbove_lt_succAbove_iff.2 hab, Fin.succAbove_lt_succAbove_iff.2 hbc,
        hlt.2 hcb, hlt.2 hba⟩
    · rintro ⟨a, b, c, d, hab, hbc, hcd, hbc', hcd', hda⟩
      exact h4123 ⟨p.succAbove a, p.succAbove b, p.succAbove c, p.succAbove d,
        Fin.succAbove_lt_succAbove_iff.2 hab, Fin.succAbove_lt_succAbove_iff.2 hbc,
        Fin.succAbove_lt_succAbove_iff.2 hcd, hlt.2 hbc', hlt.2 hcd', hlt.2 hda⟩
    · by_contra! h
      let i : Fin (n + 1) := ⟨p.val, by omega⟩
      let j : Fin (n + 1) := ⟨p.val + 1, by omega⟩
      let k : Fin (n + 1) := ⟨p.val + 2, h⟩
      have hij : i < j := by simp [i, j, Fin.lt_def]
      have hjk : j < k := by simp [j, k, Fin.lt_def]
      exact h4123 ⟨p, p.succAbove i, p.succAbove j, p.succAbove k,
        (Fin.lt_succAbove_iff_le_castSucc ..).2 le_rfl, Fin.succAbove_lt_succAbove_iff.2 hij,
        Fin.succAbove_lt_succAbove_iff.2 hjk, hlt.2 (hsuffix i j le_rfl hij),
        hlt.2 (hsuffix j k (Nat.le_succ _) hjk), by rw [hval, hmax]; exact Fin.castSucc_lt_last _⟩
  · rintro ⟨⟨h321, h4123⟩, hsize, hsuffix⟩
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
    · rintro ⟨a, b, c, d, hab, hbc, hcd, hbc', hcd', hda⟩
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (hne hbc')
      obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq (hne hcd')
      obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq (hne hda)
      have hbc := Fin.succAbove_lt_succAbove_iff.1 hbc
      have hcd := Fin.succAbove_lt_succAbove_iff.1 hcd
      by_cases ha : a = p
      · have hb := (Fin.lt_succAbove_iff_le_castSucc ..).1 (ha ▸ hab)
        have hd := d.is_lt
        simp only [Fin.lt_def] at hbc hcd
        omega
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
        exact h4123 ⟨a, b, c, d, Fin.succAbove_lt_succAbove_iff.1 hab, hbc, hcd,
          hlt.1 hbc', hlt.1 hcd', hlt.1 hda⟩

private abbrev SlotFiber {n : ℕ} (p : Fin (n + 2)) :=
  {τ : Equiv.Perm (Fin (n + 1)) // IsAvoider (insertMaxEquiv n (p, τ))}

private abbrev AscendingEnd {n : ℕ} (τ : Equiv.Perm (Fin (n + 2))) : Prop :=
  τ (Fin.last n).castSucc < τ (Fin.last (n + 1))

private theorem card_avoiders_eq_sum_slots (n : ℕ) :
    Nat.card (Avoiders (n + 2)) = ∑ p : Fin (n + 2), Nat.card (SlotFiber p) := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr <|
    ((Equiv.subtypeProdEquivSigmaSubtype
      fun p τ => IsAvoider (insertMaxEquiv n (p, τ))).symm.trans
      (insertMaxEquiv n).subtypeEquivOfSubtype).symm

private theorem card_slot_of_early {n : ℕ} (p : Fin (n + 2)) (hp : p.val + 2 < n + 1) :
    Nat.card (SlotFiber p) = 0 :=
  Nat.card_eq_zero.2 <| Or.inl ⟨fun τ => hp.not_ge ((avoids_insertMax_iff p τ.val).1 τ.2).2.1⟩

private theorem card_slot_of_final_two {n : ℕ} (p : Fin (n + 2)) (hp : n ≤ p.val) :
    Nat.card (SlotFiber p) = Nat.card (Avoiders (n + 1)) := by
  apply Nat.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
  rw [avoids_insertMax_iff]
  refine and_iff_left ⟨by omega, fun i j hi hij => ?_⟩
  have hj := j.is_lt
  have hij' := Fin.lt_def.mp hij
  omega

private theorem card_slot_third_last (n : ℕ) :
    Nat.card (SlotFiber (Fin.last n).castSucc.castSucc) =
      Nat.card {τ : Avoiders (n + 2) // AscendingEnd τ.val} := by
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (p := IsAvoider) AscendingEnd)]
  apply Nat.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
  rw [avoids_insertMax_iff]
  simp only [Fin.val_castSucc, Fin.val_last, le_refl, true_and, and_congr_right_iff]
  intro _
  constructor
  · intro h
    exact h _ _ (by simp) (by simp [Fin.lt_def])
  · intro h i j hi hij
    have hj := j.is_lt
    simp only [Fin.lt_def] at hij
    have hi' : i = (Fin.last n).castSucc := Fin.ext (by simp; omega)
    have hj' : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
    simpa only [hi', hj'] using h

-- A final descent in an avoider forces the maximum into the penultimate slot.
private theorem not_ascendingEnd_iff {n : ℕ} (σ : Avoiders (n + 2)) :
    ¬ AscendingEnd σ.val ↔ σ.val (Fin.last n).castSucc = Fin.last (n + 1) := by
  let p := σ.val.symm (Fin.last (n + 1))
  have hp : σ.val p = Fin.last (n + 1) := σ.val.apply_symm_apply _
  change ¬ σ.val (Fin.last n).castSucc < σ.val (Fin.last (n + 1)) ↔ _
  constructor
  · intro h
    have hd : σ.val (Fin.last (n + 1)) < σ.val (Fin.last n).castSucc :=
      lt_of_le_of_ne (le_of_not_gt h) (fun he => (Fin.castSucc_lt_last (Fin.last n)).ne
        (σ.val.injective he.symm))
    rcases lt_trichotomy p (Fin.last n).castSucc with hlt | heq | hgt
    · exact (σ.2.1 ((hasPattern_pat321_iff _).2 ⟨p, (Fin.last n).castSucc, Fin.last (n + 1),
        hlt, Fin.castSucc_lt_last _, hd, lt_of_le_of_ne (hp ▸ Fin.le_last _)
          (fun he => hlt.ne (σ.val.injective he.symm))⟩)).elim
    · simpa only [heq] using hp
    · have hp' : p = Fin.last (n + 1) := Fin.ext (by
        have h := p.is_lt
        simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hgt ⊢
        omega)
      rw [← hp', hp] at hd
      exact ((not_lt_of_ge (Fin.le_last _)) hd).elim
  · intro hp' h
    rw [hp'] at h
    exact (not_lt_of_ge (Fin.le_last _)) h

private theorem card_descending_end (n : ℕ) :
    Nat.card {σ : Avoiders (n + 2) // ¬ AscendingEnd σ.val} = Nat.card (Avoiders (n + 1)) := by
  let p := (Fin.last n).castSucc
  rw [← card_slot_of_final_two p (by simp [p])]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun τ : SlotFiber p =>
    ⟨⟨insertMaxEquiv n (p, τ.val), τ.2⟩, (not_ascendingEnd_iff _).2 (insertMax_at p τ.val)⟩) ?_
  constructor
  · intro τ₁ τ₂ h
    apply Subtype.ext
    exact congrArg Prod.snd ((insertMaxEquiv n).injective (congrArg (fun σ => σ.val.val) h))
  · intro σ
    obtain ⟨⟨q, τ⟩, h⟩ := (insertMaxEquiv n).surjective σ.val.val
    have hq : q = p := σ.val.val.injective (by
      calc
        σ.val.val q = Fin.last (n + 1) := h ▸ insertMax_at q τ
        _ = σ.val.val p := ((not_ascendingEnd_iff σ.val).1 σ.2).symm)
    subst q
    exact ⟨⟨τ, h ▸ σ.val.2⟩, Subtype.ext (Subtype.ext h)⟩

private theorem card_avoiders_recurrence (n : ℕ) :
    Nat.card (Avoiders (n + 3)) + Nat.card (Avoiders (n + 1)) =
      3 * Nat.card (Avoiders (n + 2)) := by
  classical
  rw [card_avoiders_eq_sum_slots (n + 1)]
  simp only [Fin.sum_univ_castSucc, card_slot_of_final_two (Fin.last (n + 2)) (by simp),
    card_slot_of_final_two (Fin.last (n + 1)).castSucc (by simp), card_slot_third_last]
  have hzero : ∑ i : Fin n, Nat.card (SlotFiber i.castSucc.castSucc.castSucc) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact card_slot_of_early _ (Nat.add_lt_add_right i.is_lt 2)
  rw [hzero]
  simp only [show n + 1 + 1 = n + 2 from rfl, zero_add]
  have hsplit := Nat.card_congr (Equiv.sumCompl (fun τ : Avoiders (n + 2) => AscendingEnd τ.val))
  rw [Nat.card_sum, card_descending_end] at hsplit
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

/-- **$(321, 4123)$-avoiding permutations are counted by odd-indexed Fibonacci numbers.** For
every $n \ge 1$, the number of permutations of $\{0, 1, \dots, n-1\}$ that avoid both patterns
$321$ and $4123$, that is, contain neither of them, is the Fibonacci number $F_{2n-1}$, where
$F_0 = 0$ and $F_1 = 1$.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", Proposition 1. -/
public theorem card_avoid_321_4123 (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123} =
      Nat.fib (2 * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using card_avoiders_fib m


@[expose] public section

/-- A Dyck word has height at most `3` when no prefix has
more than three more `U`s than `D`s (the height-`3` analogue
of `MetaMathlibExt.IsDyckHeightAtMostTwo`).

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 3
(Dyck paths of height at most `3`). -/
def IsDyckHeightAtMostThree (p : DyckWord) : Prop :=
  ∀ i ≤ p.toList.length,
    (p.toList.take i).count DyckStep.U ≤ (p.toList.take i).count DyckStep.D + 3

/-- The empty Dyck word has height at most `3`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 3. -/
theorem isDyckHeightAtMostThree_zero : IsDyckHeightAtMostThree 0 := by
  intro i _
  rw [(DyckWord.toList_eq_nil (p := 0)).mpr rfl]
  simp

end

open DyckStep (U D)

/-- **Prefix balances in the strip from zero to three.** A Dyck word has height at most three
exactly when the signed balance of every prefix belongs to the integer interval $[0,3]$. -/
public theorem _root_.MetaMathlibExt.isDyckHeightAtMostThree_iff_prefix_balance (p : DyckWord) :
    IsDyckHeightAtMostThree p ↔ ∀ i : Fin (p.toList.length + 1),
      let b : ℤ := ((p.toList.take i).count U : ℤ) - (p.toList.take i).count D
      0 ≤ b ∧ b ≤ 3 := by
  constructor
  · intro h i
    have hl := p.count_D_le_count_U i
    have hu := h i (by omega)
    dsimp only
    omega
  · intro h i hi
    have hu := (h ⟨i, by omega⟩).2
    change ((p.toList.take i).count U : ℤ) - (p.toList.take i).count D ≤ 3 at hu
    omega

open MetaMathlibExt (isDyckHeightAtMostThree_iff_prefix_balance)

private def stepRise : DyckStep → ℤ
  | U => 1
  | D => -1

-- A walk may start above zero, but it ends at zero and stays between zero and three.
private def InStrip (h : ℤ) : List DyckStep → Prop
  | [] => h = 0
  | s :: w => (0 ≤ h ∧ h ≤ 3) ∧ InStrip (h + stepRise s) w

private def heightAfter (h : ℤ) (w : List DyckStep) : ℤ :=
  h + (w.count U : ℤ) - w.count D

private theorem heightAfter_cons (h : ℤ) (s : DyckStep) (w : List DyckStep) :
    heightAfter h (s :: w) = heightAfter (h + stepRise s) w := by
  cases s <;> simp [heightAfter, stepRise] <;> omega

private theorem inStrip_iff (h : ℤ) (w : List DyckStep) : InStrip h w ↔
    heightAfter h w = 0 ∧ ∀ i ≤ w.length,
      0 ≤ heightAfter h (w.take i) ∧ heightAfter h (w.take i) ≤ 3 := by
  induction w generalizing h with
  | nil =>
    simp only [InStrip, heightAfter, List.length_nil, List.count_nil, Nat.cast_zero,
      add_zero, sub_zero, List.take_nil]
    exact ⟨fun hh ↦ ⟨hh, fun _ _ ↦ by simp [hh]⟩, And.left⟩
  | cons s w ih =>
    rw [InStrip, ih, heightAfter_cons]
    constructor
    · rintro ⟨hh, he, hb⟩
      refine ⟨he, ?_⟩
      intro i hi
      cases i with
      | zero => simpa [heightAfter] using hh
      | succ i => simpa only [List.take_succ_cons, heightAfter_cons] using hb i (by simpa using hi)
    · rintro ⟨he, hb⟩
      refine ⟨?_, he, fun i hi ↦ ?_⟩
      · simpa [heightAfter] using hb 0 (Nat.zero_le _)
      · simpa only [List.take_succ_cons, heightAfter_cons] using hb (i + 1) (by simpa using hi)

private theorem inStrip_start {h : ℤ} {w : List DyckStep} (hw : InStrip h w) :
    0 ≤ h ∧ h ≤ 3 := by
  simpa [heightAfter] using ((inStrip_iff h w).mp hw).2 0 (Nat.zero_le _)

private def StripWalk (n : ℕ) (h : ℤ) :=
  {w : List DyckStep // w.length = 2 * n ∧ InStrip h w}

private def boundedDyckEquiv (n : ℕ) :
    {p : DyckWord // p.semilength = n ∧ IsDyckHeightAtMostThree p} ≃ StripWalk n 0 where
  toFun p := ⟨p.val.toList, by rw [← p.val.two_mul_semilength_eq_length, p.property.1],
    (inStrip_iff _ _).mpr ⟨by simp [heightAfter, p.val.count_U_eq_count_D], fun i hi ↦ by
      simpa [heightAfter] using (isDyckHeightAtMostThree_iff_prefix_balance p.val).mp p.property.2
        ⟨i, by omega⟩⟩⟩
  invFun w := by
    obtain ⟨he, hb⟩ := (inStrip_iff _ _).mp w.property.2
    let p : DyckWord := ⟨w.val, by simp only [heightAfter, zero_add] at he; omega, fun i ↦ by
      obtain h | h := le_total i w.val.length
      · have hl := (hb i h).1
        simp only [heightAfter, zero_add] at hl
        omega
      · rw [List.take_of_length_le h]
        simp only [heightAfter, zero_add] at he
        omega⟩
    refine ⟨p, ?_, (isDyckHeightAtMostThree_iff_prefix_balance p).mpr fun i ↦ ?_⟩
    · have h := p.two_mul_semilength_eq_length.trans w.property.1
      omega
    · simpa [p, heightAfter] using hb i (Nat.lt_succ_iff.mp i.isLt)
  left_inv p := Subtype.ext (DyckWord.ext (by rfl))
  right_inv w := Subtype.ext (by rfl)

private def prependPair {n : ℕ} {h : ℤ} (a b : DyckStep)
    (hh : 0 ≤ h ∧ h ≤ 3) (ha : 0 ≤ h + stepRise a ∧ h + stepRise a ≤ 3)
    (w : StripWalk n (h + stepRise a + stepRise b)) : StripWalk (n + 1) h :=
  ⟨a :: b :: w.val, by simp only [List.length_cons, w.property.1]; omega, hh, ha, w.property.2⟩

private theorem exists_two_steps {n : ℕ} {w : List DyckStep} (hw : w.length = 2 * (n + 1)) :
    ∃ a b tail, w = a :: b :: tail ∧ tail.length = 2 * n := by
  cases w with
  | nil => simp at hw
  | cons a w =>
    cases w with
    | nil => simp at hw; omega
    | cons b tail => exact ⟨a, b, tail, rfl, by simp only [List.length_cons] at hw; omega⟩

/-- Consider two `prependPair` constructions with the same semilength index `n` and starting
height `h`. The starting height and the height after the first step of each construction lie in
`[0, 3]`. Each input tail is a `StripWalk n` starting at the height reached after its own two
steps. If the resulting walks are equal, their first steps, second steps, and underlying tail
lists are equal. -/
private theorem prependPair_inj {n : ℕ} {h : ℤ} {a b a' b' : DyckStep} {hh hh' ha ha' w w'}
    (he : prependPair (n := n) (h := h) a b hh ha w = prependPair a' b' hh' ha' w') :
    a = a' ∧ b = b' ∧ w.val = w'.val := by
  obtain ⟨ha, he⟩ := List.cons.inj (congrArg Subtype.val he)
  exact ⟨ha, List.cons.inj he⟩

-- From height zero, the first pair is UD or UU.
private noncomputable def stripWalkZeroSucc (n : ℕ) :
    (StripWalk n 0 ⊕ StripWalk n 2) ≃ StripWalk (n + 1) 0 := by
  let f := Sum.elim (prependPair U D (h := 0) (by decide) (by decide) :
      StripWalk n 0 → StripWalk (n + 1) 0)
    (prependPair U U (h := 0) (by decide) (by decide) : StripWalk n 2 → StripWalk (n + 1) 0)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    rcases x with x | x <;> rcases y with y | y <;>
      dsimp only [f, Sum.elim] at h <;> obtain ⟨⟨⟩, ⟨⟩, hw⟩ := prependPair_inj h
    all_goals rw [Subtype.ext hw]
  · rintro ⟨w, hl, hw⟩
    obtain ⟨a, b, tail, rfl, ht⟩ := exists_two_steps hl
    cases a with
    | U =>
      cases b with
      | U => exact ⟨Sum.inr ⟨tail, ht, hw.2.2⟩, rfl⟩
      | D => exact ⟨Sum.inl ⟨tail, ht, hw.2.2⟩, rfl⟩
    | D => exact False.elim ((by decide : ¬ 0 ≤ (0 : ℤ) + stepRise D) hw.2.1.1)

-- From height two, DD goes to zero, while UD and DU both return to two.
private noncomputable def stripWalkTwoSucc (n : ℕ) :
    (StripWalk n 0 ⊕ (Bool × StripWalk n 2)) ≃ StripWalk (n + 1) 2 := by
  let f := Sum.elim (prependPair D D (h := 2) (by decide) (by decide) :
      StripWalk n 0 → StripWalk (n + 1) 2)
    (fun (x : Bool × StripWalk n 2) ↦ match x with
      | (false, w) => prependPair U D (by decide) (by decide) w
      | (true, w) => prependPair D U (by decide) (by decide) w)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    rcases x with x | ⟨_ | _, x⟩ <;> rcases y with y | ⟨_ | _, y⟩ <;>
      dsimp only [f, Sum.elim] at h <;> obtain ⟨⟨⟩, ⟨⟩, hw⟩ := prependPair_inj h
    all_goals rw [Subtype.ext hw]
  · rintro ⟨w, hl, hw⟩
    obtain ⟨a, b, tail, rfl, ht⟩ := exists_two_steps hl
    cases a <;> cases b
    · exact False.elim ((by decide : ¬ (2 : ℤ) + stepRise U + stepRise U ≤ 3)
        (inStrip_start hw.2.2).2)
    · exact ⟨Sum.inr (false, ⟨tail, ht, hw.2.2⟩), rfl⟩
    · exact ⟨Sum.inr (true, ⟨tail, ht, hw.2.2⟩), rfl⟩
    · exact ⟨Sum.inl ⟨tail, ht, hw.2.2⟩, rfl⟩

private theorem stripWalk_zero_nil (h : ℤ) (p : StripWalk 0 h) : p.val = [] :=
  List.length_eq_zero_iff.mp p.property.1

private instance (h : ℤ) : Subsingleton (StripWalk 0 h) :=
  ⟨fun p q ↦ Subtype.ext ((stripWalk_zero_nil h p).trans (stripWalk_zero_nil h q).symm)⟩

private theorem stripWalkFinite (n : ℕ) : Finite (StripWalk n 0) ∧ Finite (StripWalk n 2) := by
  induction n with
  | zero => exact ⟨Finite.of_subsingleton, Finite.of_subsingleton⟩
  | succ n ih =>
    obtain ⟨_, _⟩ := ih
    exact ⟨Finite.of_equiv _ (stripWalkZeroSucc n), Finite.of_equiv _ (stripWalkTwoSucc n)⟩

private theorem card_stripWalk_succ (n : ℕ) :
    Nat.card (StripWalk (n + 1) 0) = Nat.card (StripWalk n 0) + Nat.card (StripWalk n 2) ∧
    Nat.card (StripWalk (n + 1) 2) = Nat.card (StripWalk n 0) + 2 * Nat.card (StripWalk n 2) := by
  obtain ⟨_, _⟩ := stripWalkFinite n
  constructor
  · rw [← Nat.card_congr (stripWalkZeroSucc n), Nat.card_sum]
  · rw [← Nat.card_congr (stripWalkTwoSucc n), Nat.card_sum, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

private theorem card_stripWalk_fib (n : ℕ) :
    Nat.card (StripWalk (n + 1) 0) = Nat.fib (2 * n + 1) ∧
    Nat.card (StripWalk (n + 1) 2) = Nat.fib (2 * n + 2) := by
  induction n with
  | zero =>
    obtain ⟨h₀, h₂⟩ := card_stripWalk_succ 0
    have : Nonempty (StripWalk 0 0) := ⟨⟨[], rfl, rfl⟩⟩
    have : IsEmpty (StripWalk 0 2) := ⟨fun p ↦ by
      have h := p.property.2
      rw [stripWalk_zero_nil 2 p, InStrip] at h
      omega⟩
    simp only [Nat.card_unique (α := StripWalk 0 0), Nat.card_of_isEmpty (α := StripWalk 0 2),
      mul_zero, add_zero, zero_add, Nat.fib_one, Nat.fib_two] at h₀ h₂ ⊢
    exact ⟨h₀, h₂⟩
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih
    obtain ⟨h₀, h₂⟩ := card_stripWalk_succ (n + 1)
    rw [ha, hb] at h₀ h₂
    have h03 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    have h04 : 2 * (n + 1) + 2 = (2 * n + 2) + 2 := by omega
    have hf₀ : Nat.fib (2 * n + 1 + 2) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) :=
      Nat.fib_add_two
    have hf₂ : Nat.fib (2 * n + 2 + 2) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 1 + 2) :=
      Nat.fib_add_two
    rw [h03, h04, hf₂, hf₀]
    exact ⟨h₀, by omega⟩

/-- **Proposition 3**: for every `n`, `Sₙ(321, 4123)` is in
bijection with the Dyck paths of semilength `n` and height at
most `3` (Mathlib `DyckWord`s, `IsDyckHeightAtMostThree`).

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 3. -/
public theorem avoid_321_4123_equiv_dyck_height_le_three (n : ℕ) :
    Nonempty ({σ : Equiv.Perm (Fin n) //
        ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123} ≃
      {p : DyckWord // p.semilength = n ∧ IsDyckHeightAtMostThree p}) := by
  classical
  have : Finite {p : DyckWord // p.semilength = n ∧ IsDyckHeightAtMostThree p} :=
    Finite.of_injective (fun p ↦ (⟨p.val, p.property.1⟩ : {p : DyckWord // p.semilength = n}))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun p : {p : DyckWord // p.semilength = n} ↦ p.val) h))
  let : Fintype {p : DyckWord // p.semilength = n ∧ IsDyckHeightAtMostThree p} := Fintype.ofFinite _
  apply Nonempty.intro
  apply Fintype.equivOfCardEq
  simp_rw [← Nat.card_eq_fintype_card]
  cases n with
  | zero =>
    change Nat.card (Avoiders 0) = _
    rw [card_avoiders_small 0 (by decide), Nat.factorial_zero]
    symm
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨0, rfl, isDyckHeightAtMostThree_zero⟩, fun p ↦ Subtype.ext ?_⟩
    exact DyckWord.toList_eq_nil.mp (List.length_eq_zero_iff.mp (by
      rw [← p.val.two_mul_semilength_eq_length, p.property.1]))
  | succ n =>
    rw [card_avoid_321_4123 _ (by omega), Nat.card_congr (boundedDyckEquiv (n + 1)),
      (card_stripWalk_fib n).1, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

end MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted
