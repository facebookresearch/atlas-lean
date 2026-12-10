/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacity
public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Enumerative.MotzkinCentralTrinomial
import MathlibExt.Combinatorics.Enumerative.MotzkinHumpPeakHeight

/-! # Restricted smooth words and grand Motzkin numbers

For $n \ge 1$, restricted smooth words of length $n$ are counted by the central trinomial
coefficient of order $n-1$. Subtracting one from each letter identifies the words with
nonnegative walks starting at zero and having no horizontal step at zero. More generally,
we match such walks starting at height $h$ with unrestricted step sequences whose total
displacement lies in $[-h,h]$. At $h=0$ these sequences are exactly the grand Motzkin paths.

## References

* Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According to Capacity*,
  INTEGERS 25 (2025), Article A5, pp. 1–36, Theorem 11, p. 32 (proof on pp. 32–34).
  https://math.colgate.edu/~integers/z5/z5.pdf
  We use the word-to-walk correspondence from the paper and give a recursive proof of the count.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Restricted smooth words.** For $n \ge 0$, the set $\mathcal{R}^{\ast}_n$ of restricted smooth
words of length $n$ consists of the smooth words of length $n$ in which no two adjacent letters
are both equal to $1$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 4, definition of restricted smooth words. -/
public def restrictedSmoothWords (n : ℕ) : Finset (Fin n → ℕ) :=
  (smoothWords n).filter fun w => ∀ i j : Fin n, j.val = i.val + 1 → ¬(w i = 1 ∧ w j = 1)

end

/-- **Characterization of restricted smooth words.** A word of length $n$ belongs to the restricted
smooth words if and only if its letters are positive, it starts at $1$ when nonempty, and adjacent
letters differ by at most one and are not both $1$. -/
public theorem mem_restrictedSmoothWords_iff {n : ℕ} (w : Fin n → ℕ) :
    w ∈ restrictedSmoothWords n ↔ (∀ i, 1 ≤ w i) ∧ (∀ i : Fin n, i.val = 0 → w i = 1) ∧
      ∀ i j : Fin n, j.val = i.val + 1 →
        w j ≤ w i + 1 ∧ w i ≤ w j + 1 ∧ ¬(w i = 1 ∧ w j = 1) := by
  simp only [restrictedSmoothWords, Finset.mem_filter, mem_smoothWords_iff]
  constructor
  · rintro ⟨⟨hpos, hfirst, hstep⟩, hflat⟩
    exact ⟨hpos, hfirst, fun i j hij => ⟨(hstep i j hij).1, (hstep i j hij).2, hflat i j hij⟩⟩
  · rintro ⟨hpos, hfirst, hstep⟩
    exact ⟨⟨hpos, hfirst, fun i j hij => ⟨(hstep i j hij).1, (hstep i j hij).2.1⟩⟩,
      fun i j hij => (hstep i j hij).2.2⟩

namespace RestrictedSmoothWordCount

-- A walk may move by at most one in either direction, but may not stay at zero.
private def Follows (h b : ℕ) : Prop := b ≤ h + 1 ∧ h ≤ b + 1 ∧ ¬(h = 0 ∧ b = 0)

private def Walk (n h : ℕ) :=
  { w : Fin (n + 1) → ℕ // w 0 = h ∧ ∀ i : Fin n, Follows (w i.castSucc) (w i.succ) }

private def wordsEquivWalk (n : ℕ) : ↥(restrictedSmoothWords (n + 1)) ≃ Walk n 0 where
  toFun w := ⟨fun i => w.val i - 1, by
    obtain ⟨hpos, hfirst, hstep⟩ := (mem_restrictedSmoothWords_iff _).mp w.property
    refine ⟨by simp [hfirst 0 rfl], fun i => ?_⟩
    have hi := hpos i.castSucc
    have hj := hpos i.succ
    have := hstep i.castSucc i.succ rfl
    dsimp [Follows]
    omega⟩
  invFun w := ⟨fun i => w.val i + 1, (mem_restrictedSmoothWords_iff _).mpr (by
    refine ⟨fun i => Nat.succ_le_succ (Nat.zero_le _), ?_, ?_⟩
    · intro i hi
      have h : i = 0 := Fin.ext hi
      simp [h, w.property.1]
    · intro i j hij
      let k : Fin n := ⟨i.val, by omega⟩
      have hi : k.castSucc = i := Fin.ext rfl
      have hj : k.succ = j := Fin.ext hij.symm
      have hh := w.property.2 k
      rw [hi, hj] at hh
      simp only [Follows] at hh
      omega)⟩
  left_inv w := Subtype.ext (funext (fun i => by
    have := ((mem_restrictedSmoothWords_iff _).mp w.property).1 i
    dsimp
    omega))
  right_inv w := Subtype.ext (funext (fun i => Nat.add_sub_cancel (w.val i) 1))

-- Remove the first vertex and record the new initial height.
private def splitWalk (n h : ℕ) : Walk (n + 1) h ≃ Σ b : { b // Follows h b }, Walk n b.val where
  toFun w :=
    ⟨⟨Fin.tail w.val 0, by simpa [Fin.tail, w.property.1] using w.property.2 0⟩,
      ⟨Fin.tail w.val, rfl, fun i => by
        simpa only [Fin.tail, Fin.castSucc_succ] using w.property.2 i.succ⟩⟩
  invFun b := ⟨Fin.cons h b.2.val, Fin.cons_zero _ _, fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [b.2.property.1] using b.1.property
    · simpa only [Fin.castSucc_succ, Fin.cons_succ] using b.2.property.2 j⟩
  left_inv w := Subtype.ext ((congrArg (fun x => Fin.cons x (Fin.tail w.val))
    w.property.1.symm).trans (Fin.cons_self_tail w.val))
  right_inv := by
    rintro ⟨⟨b, hb⟩, ⟨w, hw, hs⟩⟩
    have ht := Fin.tail_cons (α := fun _ : Fin (n + 2) => ℕ) h w
    apply Sigma.subtype_ext
    · exact Subtype.ext ((congrFun ht 0).trans hw)
    · exact ht

-- Only the total displacement is bounded; intermediate heights are unrestricted.
private def Band (n h : ℕ) :=
  { w : Fin n → Fin 3 // -(h : ℤ) ≤ motzkinPrefixHeight w n ∧ motzkinPrefixHeight w n ≤ h }

private def StepChoice (h : ℕ) (z : ℤ) :=
  { a : Fin 3 // -(h : ℤ) ≤ motzkinStep a + z ∧ motzkinStep a + z ≤ h }

private def NextChoice (h : ℕ) (z : ℤ) :=
  { b : ℕ // Follows h b ∧ -(b : ℤ) ≤ z ∧ z ≤ b }

-- For positive h, subtract the first step from the relevant endpoint of the band.
-- For h = 0 the first step is uniquely determined by the suffix displacement.
private noncomputable def stepChoiceEquiv (h : ℕ) (z : ℤ) : StepChoice h z ≃ NextChoice h z := by
  cases h with
  | zero =>
    refine Equiv.ofBijective (fun a => ⟨1, ?_⟩) ⟨?_, ?_⟩
    · rcases a.property with ⟨hl, hu⟩
      have ha := a.val.isLt
      simp only [Follows, Nat.cast_zero, Nat.cast_one, neg_zero, motzkinStep_eq_sub_one] at hl hu ⊢
      omega
    · intro a b _
      apply Subtype.ext
      apply Fin.ext
      have ha := a.property
      have hb := b.property
      simp only [motzkinStep_eq_sub_one, Nat.cast_zero, neg_zero] at ha hb
      omega
    · intro b
      have hb : b.val = 1 := by
        have hb := b.property.1
        simp only [Follows, zero_add, true_and] at hb
        exact Nat.le_antisymm hb.1 (Nat.one_le_iff_ne_zero.mpr hb.2.2)
      have hz := b.property.2
      rw [hb] at hz
      refine ⟨⟨⟨(1 - z).toNat, by omega⟩, ?_⟩, Subtype.ext hb.symm⟩
      simp only [motzkinStep_eq_sub_one, Nat.cast_zero, neg_zero]
      omega
  | succ h =>
    let next (a : Fin 3) : ℤ := (h + 1 : ℕ) + if z < 0 then motzkinStep a else -motzkinStep a
    have hnext (a : Fin 3) : 0 ≤ next a := by
      have ha := a.isLt
      by_cases hz : z < 0 <;>
        simp only [next, hz, ite_true, ite_false, motzkinStep_eq_sub_one] <;> omega
    refine Equiv.ofBijective (fun a => ⟨(next a.val).toNat, ?_⟩) ⟨?_, ?_⟩
    · have ha := a.val.isLt
      have hb := Int.toNat_of_nonneg (hnext a.val)
      have hs := a.property
      by_cases hz : z < 0 <;>
        simp only [Follows, next, hz, ite_true, ite_false, motzkinStep_eq_sub_one] at hb hs ⊢ <;>
        omega
    · intro a b hab
      have hab' := congrArg Subtype.val hab
      change (next a.val).toNat = (next b.val).toNat at hab'
      have heq : next a.val = next b.val := by
        rw [← Int.toNat_of_nonneg (hnext a.val), ← Int.toNat_of_nonneg (hnext b.val), hab']
      apply Subtype.ext
      apply Fin.ext
      by_cases hz : z < 0 <;>
        simp only [next, hz, ite_true, ite_false, motzkinStep_eq_sub_one] at heq <;> omega
    · intro b
      have hb := b.property.1
      have hz' := b.property.2
      let k : ℤ := 1 + if z < 0 then (b.val : ℤ) - (h + 1 : ℕ) else (h + 1 : ℕ) - b.val
      have hk : k.toNat < 3 := by
        by_cases hz : z < 0 <;> simp only [Follows, k, hz, ite_true, ite_false] at hb ⊢ <;> omega
      refine ⟨⟨⟨k.toNat, hk⟩, ?_⟩, ?_⟩
      · by_cases hz : z < 0 <;>
          simp only [Follows, motzkinStep_eq_sub_one, k, hz, ite_true, ite_false] at hb ⊢ <;> omega
      · apply Subtype.ext
        change (next ⟨k.toNat, hk⟩).toNat = b.val
        by_cases hz : z < 0 <;>
          simp only [Follows, next, motzkinStep_eq_sub_one, k, hz, ite_true, ite_false] at hb ⊢ <;>
          omega

private def splitBand (n h : ℕ) : Band (n + 1) h ≃
    Σ w : Fin n → Fin 3, StepChoice h (motzkinPrefixHeight w n) :=
  ((Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3)).symm.trans (Equiv.prodComm _ _)).subtypeEquiv
    (fun w => by
      have hw := motzkinPrefixHeight_cons_succ (w 0) (Fin.tail w) n
      rw [Fin.cons_self_tail] at hw
      simp only [hw]
      rfl) |>.trans (Equiv.subtypeProdEquivSigmaSubtype _)

private def swapNextChoice (n h : ℕ) : (Σ b : { b // Follows h b }, Band n b.val) ≃
    Σ w : Fin n → Fin 3, NextChoice h (motzkinPrefixHeight w n) where
  toFun x := ⟨x.2.val, ⟨x.1.val, x.1.property, x.2.property⟩⟩
  invFun x := ⟨⟨x.2.val, x.2.property.1⟩, ⟨x.1, x.2.property.2⟩⟩

private noncomputable def walkEquivBand : (n h : ℕ) → Walk n h ≃ Band n h
  | 0, h =>
    { toFun := fun _ => ⟨Fin.elim0, by simp⟩
      invFun := fun _ => ⟨fun _ => h, rfl, Fin.elim0⟩
      left_inv := fun w => Subtype.ext (funext (fun i => by
        have hi : i = 0 := Fin.eq_zero i
        simpa only [hi] using w.property.1.symm))
      right_inv := fun _ => Subtype.ext (funext (fun i => Fin.elim0 i)) }
  | n + 1, h => calc
    Walk (n + 1) h ≃ Σ b : { b // Follows h b }, Walk n b.val := splitWalk n h
    _ ≃ Σ b : { b // Follows h b }, Band n b.val :=
      Equiv.sigmaCongrRight fun b => walkEquivBand n b.val
    _ ≃ Σ w : Fin n → Fin 3, NextChoice h (motzkinPrefixHeight w n) := swapNextChoice n h
    _ ≃ Σ w : Fin n → Fin 3, StepChoice h (motzkinPrefixHeight w n) :=
      Equiv.sigmaCongrRight fun w => (stepChoiceEquiv h (motzkinPrefixHeight w n)).symm
    _ ≃ Band (n + 1) h := (splitBand n h).symm

-- A bridge has twice as many moving steps as up steps.
private def movingPositions {n : ℕ} (w : Fin n → Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun i => w i ≠ 1

private def upPositions {n : ℕ} (w : Fin n → Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun i => w i = 2

private theorem displacement_eq_cards {n : ℕ} (w : Fin n → Fin 3) :
    motzkinPrefixHeight w n = 2 * ((upPositions w).card : ℤ) - (movingPositions w).card := by
  rw [← motzkinPrefixHeight_total]
  calc
    (∑ i, motzkinStep (w i)) =
        ∑ i, ((if w i = 2 then 2 else 0) - (if w i ≠ 1 then 1 else 0) : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [motzkinStep_eq_sub_one]
      generalize w i = a
      fin_cases a <;> decide
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [upPositions, movingPositions, mul_comm]

private abbrev BridgeData (n : ℕ) :=
  Σ k : Fin (n / 2 + 1),
    Σ s : (Finset.univ : Finset (Fin n)).powersetCard (2 * k.val), ↥(s.val.powersetCard k.val)

private theorem bridgeData_ext {n : ℕ} {a b : BridgeData n}
    (hs : a.2.1.val = b.2.1.val) (ht : a.2.2.val = b.2.2.val) : a = b := by
  rcases a with ⟨⟨k, hk⟩, ⟨s, hs₁⟩, ⟨t, ht₁⟩⟩
  rcases b with ⟨⟨l, hl⟩, ⟨s', hs₂⟩, ⟨t', ht₂⟩⟩
  change s = s' at hs
  change t = t' at ht
  subst s'
  subst t'
  have h : k = l := (Finset.mem_powersetCard.mp ht₁).2.symm.trans
    (Finset.mem_powersetCard.mp ht₂).2
  subst l
  rfl

private def encodeBridge {n : ℕ} (w : Band n 0) : BridgeData n := by
  have hw := w.property
  rw [displacement_eq_cards] at hw
  have hcard : (movingPositions w.val).card = 2 * (upPositions w.val).card := by omega
  have hle := Finset.card_le_univ (movingPositions w.val)
  rw [Fintype.card_fin] at hle
  refine ⟨⟨(upPositions w.val).card, by omega⟩, ⟨movingPositions w.val, ?_⟩,
    ⟨upPositions w.val, ?_⟩⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
  · apply Finset.mem_powersetCard.mpr
    refine ⟨?_, rfl⟩
    intro i hi
    have hi' : w.val i = 2 := (Finset.mem_filter.mp hi).2
    simp [movingPositions, hi']

private def stepsOfPositions {n : ℕ} (s t : Finset (Fin n)) (i : Fin n) : Fin 3 :=
  if i ∈ t then 2 else if i ∈ s then 0 else 1

private theorem upPositions_ofPositions {n : ℕ} (s t : Finset (Fin n)) :
    upPositions (stepsOfPositions s t) = t := by
  ext i
  by_cases hi : i ∈ t <;> by_cases hs : i ∈ s <;>
    simp [upPositions, stepsOfPositions, hi, hs]

private theorem movingPositions_ofPositions {n : ℕ} {s t : Finset (Fin n)} (h : t ⊆ s) :
    movingPositions (stepsOfPositions s t) = s := by
  apply Finset.ext
  intro i
  change i ∈ Finset.univ.filter (fun j => stepsOfPositions s t j ≠ 1) ↔ i ∈ s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ t
  · simp [stepsOfPositions, hi, h hi]
  · by_cases hs : i ∈ s <;> simp [stepsOfPositions, hi, hs]

-- First choose the moving positions, then the up positions among them.
private def bridgeEquiv (n : ℕ) : Band n 0 ≃ BridgeData n where
  toFun := encodeBridge
  invFun p := ⟨stepsOfPositions p.2.1.val p.2.2.val, by
    obtain ⟨hsub, ht⟩ := Finset.mem_powersetCard.mp p.2.2.property
    have hs := (Finset.mem_powersetCard.mp p.2.1.property).2
    rw [displacement_eq_cards, upPositions_ofPositions, movingPositions_ofPositions hsub]
    omega⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    change stepsOfPositions (movingPositions w.val) (upPositions w.val) i = w.val i
    simp only [stepsOfPositions, upPositions, movingPositions, Finset.mem_filter,
      Finset.mem_univ, true_and]
    generalize w.val i = a
    fin_cases a <;> decide
  right_inv p := bridgeData_ext
    (movingPositions_ofPositions (Finset.mem_powersetCard.mp p.2.2.property).1)
    (upPositions_ofPositions _ _)

private theorem card_band_zero (n : ℕ) : Nat.card (Band n 0) = trinomialCoefficient n n := by
  rw [Nat.card_congr (bridgeEquiv n), Nat.card_eq_fintype_card, trinomialCoefficient_self_eq_sum]
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.card_sigma]
  trans ∑ _ : ↥((Finset.univ : Finset (Fin n)).powersetCard (2 * k.val)), (2 * k.val).choose k.val
  · apply Finset.sum_congr rfl
    intro s _
    rw [Fintype.card_coe, Finset.card_powersetCard, (Finset.mem_powersetCard.mp s.property).2]
  · simp [Finset.card_powersetCard]

end RestrictedSmoothWordCount

open RestrictedSmoothWordCount in
/-- **Restricted smooth words are counted by grand Motzkin numbers.** For every $n \ge 1$, the
number of restricted smooth words of length $n$ is the grand Motzkin number $G_{n-1}$, that is,
the central trinomial coefficient: the coefficient of $X^{n-1}$ in $(1 + X + X^2)^{n-1}$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Theorem 11 (`integers-2025-A5-thm-11`). -/
public theorem card_restrictedSmoothWords (n : ℕ) (hn : 1 ≤ n) :
    (restrictedSmoothWords n).card = trinomialCoefficient (n - 1) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Nat.succ_sub_one, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr ((wordsEquivWalk m).trans (walkEquivBand m 0))).trans (card_band_zero m)

end MetaMathlibExt
