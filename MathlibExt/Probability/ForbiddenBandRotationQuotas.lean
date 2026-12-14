/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Cyclic-shift certificates for two-sided empirical pairing quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines sampling from finite uniform seeds. The exact quota
criterion and rotation certificate for forbidden-band couplings are local.
-/

@[expose] public section

namespace MathlibExt.Probability.ForbiddenBandRotationQuotas
open Finset

private theorem before (n k : ℕ) (lim : k ≤ n) :
    (univ.filter (fun i : Fin n ↦ i.val < k)).card=k := by
  rcases lt_or_eq_of_le lim with h|rfl
  · have e : univ.filter (fun i : Fin n ↦ i.val < k)=Iio (⟨k,h⟩ : Fin n) := by ext i; simp; rfl
    rw [e,Fin.card_Iio]
  · simp

private theorem after (n k : ℕ) (lim : k ≤ n) :
    (univ.filter (fun i : Fin n ↦ k ≤ i.val)).card=n-k := by
  have split := (univ : Finset (Fin n)).card_filter_add_card_filter_not (fun i ↦ i.val < k)
  simp only [not_lt,before n k lim,card_univ,Fintype.card_fin] at split; omega

private noncomputable def rotate {n k : ℕ} (hk : k ≤ n) : Equiv.Perm (Fin n) :=
  let f := fun i : Fin n ↦ if h : i.val < k then (⟨n-k+i.val,by omega⟩ : Fin n)
    else ⟨i.val-k,by omega⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨by
    intro i j e; apply Fin.ext; have z := congrArg Fin.val e
    dsimp only [f] at z; split_ifs at z <;> simp only at z <;> omega,rfl⟩)

/-- **Two-sided rank quotas for pairing two sorted empirical tickets outside forbidden bands.**
Partner ranks below $l_i$ are low and ranks from $u_i$ onwards are high. Between them
lies a forbidden band. On $n$ tickets per roster, both cutoffs are nondecreasing along
the source order, and $l_i≤u_i≤n$. Each target rank must be used precisely once. There
is a permissible pairing with exactly $k$ high assignments if and only if every row
before $k$ accepts high rank $n-k+i$ and every row from $k$ accepts low rank $i-k$.
Thus one cyclic shift tests the entire permutation class at the given quota. In
particular all intermediate integer quotas between two feasible ones are feasible.
Empty allowed tails, repeated cutoffs and unequal widths are permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines samplers on a finite seed space. The exact quota
and rotation criterion for forbidden-band pairings is derived here. -/
theorem quotas {n : ℕ} (l u : Fin n → ℕ) (ml : Monotone l) (mu : Monotone u)
    (band : ∀ i, l i ≤ u i ∧ u i ≤ n) :
    let fits := fun (k : ℕ) ↦ ∃ p : Equiv.Perm (Fin n),
      (∀ i,(p i).val < l i ∨ u i≤(p i).val) ∧ (univ.filter (fun i ↦ u i≤(p i).val)).card=k
    (∀ k, fits k ↔ k≤n ∧ (∀ i : Fin n,i.val < k → u i≤n-k+i.val) ∧
      (∀ i : Fin n,k ≤ i.val → i.val-k < l i)) ∧
      ∀ a b k, fits a → fits b → a≤k → k≤b → fits k := by
  classical
  intro fits
  have crit (k : ℕ) : fits k ↔ k≤n ∧ (∀ i : Fin n,i.val < k → u i≤n-k+i.val) ∧
      (∀ i : Fin n,k ≤ i.val → i.val-k < l i) := by
    constructor
    · rintro ⟨p,safe,high⟩
      let H := univ.filter (fun i ↦ u i≤(p i).val); have size : H.card=k := high
      have hn : k≤n := by simpa [←high] using card_filter_le univ (fun i ↦ u i≤(p i).val)
      refine ⟨hn,?_,?_⟩
      · intro i _; let S := H.filter (fun j ↦ i≤j)
        have split := H.card_filter_add_card_filter_not (fun j ↦ i≤j)
        have left : (H.filter (fun j ↦ ¬ i≤j)).card ≤ i.val := by
          rw [←Fin.card_Iio i]
          apply card_le_card
          intro j hj
          exact mem_Iio.mpr (lt_of_not_ge (mem_filter.mp hj).2)
        have cap : S.card ≤ n-u i := by
          rw [←after n (u i) (band i).2]; apply card_le_card_of_injOn p _ p.injective.injOn
          intro j hj; obtain ⟨h,le⟩ := mem_filter.mp hj
          exact mem_filter.mpr ⟨mem_univ _,(mu le).trans (mem_filter.mp h).2⟩
        change S.card+_ = H.card at split; omega
      · intro i _; let L := (Iic i).filter (fun j ↦ j∉H)
        have split := (Iic i).card_filter_add_card_filter_not (fun j ↦ j∉H)
        have right : ((Iic i).filter (fun j ↦ ¬j∉H)).card≤k := by
          rw [←size]; apply card_le_card; intro j hj; simpa using (mem_filter.mp hj).2
        have cap : L.card≤l i := by
          rw [←before n (l i) ((band i).1.trans (band i).2)]
          apply card_le_card_of_injOn p _ p.injective.injOn; intro j hj
          obtain ⟨le,h⟩ := mem_filter.mp hj
          have nh : ¬u j≤(p j).val := fun z ↦ h (mem_filter.mpr ⟨mem_univ _,z⟩)
          exact mem_filter.mpr ⟨mem_univ _,((safe j).resolve_right nh).trans_le (ml (mem_Iic.mp
              le))⟩
        change L.card+_ = (Iic i).card at split; rw [Fin.card_Iic] at split; omega
    · rintro ⟨hk,upper,lower⟩; let p := rotate hk
      have label (i : Fin n) : (p i).val = if i.val < k then n-k+i.val else i.val-k := by
        dsimp [p,rotate,Equiv.ofBijective]; split_ifs <;> rfl
      have high (i) : u i≤(p i).val ↔ i.val < k := by
        rw [label]; split_ifs with h
        · exact iff_of_true (upper i h) h
        · have strict := lower i (Nat.le_of_not_gt h); have b := (band i).1; omega
      refine ⟨p,?_,?_⟩
      · intro i; by_cases h : i.val < k
        · exact Or.inr ((high i).2 h)
        · exact Or.inl (by simpa only [label,ite_eq_right h] using lower i (le_of_not_gt h))
      · simpa only [high] using before n k hk
  refine ⟨crit,?_⟩; intro a b k ha hb ak kb
  obtain ⟨_,_,lo⟩ := (crit a).1 ha; obtain ⟨bn,hi,_⟩ := (crit b).1 hb
  refine (crit k).2 ⟨kb.trans bn,?_,?_⟩
  · intro i ik; have e := hi i (ik.trans_le kb); omega
  · intro i ki; have e := lo i (ak.trans ki); omega

end MathlibExt.Probability.ForbiddenBandRotationQuotas
