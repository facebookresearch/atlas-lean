/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Basic
public import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Set
import Mathlib.Tactic.Push

/-!
# Two labellings of a cycle without alternation

Label the positions `0, …, D-1` of a cycle by two predicates `A` and `B` such that every
position carries at least one label. If no three positions carry both labels and the labels never
alternate `A, B, A, B` around the cycle at four distinct positions, and `B` holds at two distinct
positions, then the `A`-positions form a cyclic interval whose interior carries no `B`
(`exists_split_of_no_alternation`). In Thomassen's proof of Kuratowski's theorem the positions are
the neighbours of a contracted vertex in rotation order, `A` and `B` mark the neighbours of the
two ends of the contracted edge, and the cyclic interval is where the edge is expanded.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- An alternation `X, Y, X, Y` at positions `s + q₁ < … < s + q₄` taken modulo `D` gives an
alternation, in one of its two phases, at positions sorted in `0, …, D-1`. -/
theorem alternation_of_rotated {D s : ℕ} (hs : s < D) (X Y : ℕ → Prop) {q₁ q₂ q₃ q₄ : ℕ}
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (h4 : q₄ < D) (h1 : X ((s + q₁) % D))
    (h2 : Y ((s + q₂) % D)) (h3 : X ((s + q₃) % D)) (h4' : Y ((s + q₄) % D)) :
    (∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < D ∧ X i ∧ Y j ∧ X k ∧ Y l) ∨
      (∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < D ∧ Y i ∧ X j ∧ Y k ∧ X l) := by
  have hmod : ∀ q, q < D → ((s + q < D ∧ (s + q) % D = s + q) ∨
      (D ≤ s + q ∧ (s + q) % D = s + q - D)) := by
    intro q hq
    rcases Nat.lt_or_ge (s + q) D with h | h
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · refine Or.inr ⟨h, ?_⟩
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  rcases hmod q₁ (by omega) with ⟨a1, e1⟩ | ⟨a1, e1⟩ <;>
    rcases hmod q₂ (by omega) with ⟨a2, e2⟩ | ⟨a2, e2⟩ <;>
    rcases hmod q₃ (by omega) with ⟨a3, e3⟩ | ⟨a3, e3⟩ <;>
    rcases hmod q₄ (by omega) with ⟨a4, e4⟩ | ⟨a4, e4⟩ <;>
    rw [e1] at h1 <;> rw [e2] at h2 <;> rw [e3] at h3 <;> rw [e4] at h4'
  · exact Or.inl ⟨_, _, _, _, by omega, by omega, by omega, by omega, h1, h2, h3, h4'⟩
  · exact Or.inr ⟨_, _, _, _, by omega, by omega, by omega, by omega, h4', h1, h2, h3⟩
  all_goals first
    | omega
    | exact Or.inl ⟨_, _, _, _, by omega, by omega, by omega, by omega, h3, h4', h1, h2⟩
    | exact Or.inr ⟨_, _, _, _, by omega, by omega, by omega, by omega, h2, h3, h4', h1⟩
    | exact Or.inl ⟨_, _, _, _, by omega, by omega, by omega, by omega, h1, h2, h3, h4'⟩

/-- **Two labellings of a cycle without alternation.** Let every position `r < D` satisfy `A r`
or `B r`, let `A` hold somewhere and `B` at two distinct positions. If no three positions
satisfy both, and there are no `i < j < k < l < D` with `A i, B j, A k, B l` or with
`B i, A j, B k, A l`, then for some start `s < D` and length `1 ≤ L ≤ D`, measuring positions
`q` from `s` around the cycle: `A` holds exactly on `q < L`, and `B` fails for `0 < q < L - 1`. -/
theorem exists_split_of_no_alternation {D : ℕ} (A B : ℕ → Prop) (hcov : ∀ r < D, A r ∨ B r)
    (hA : ∃ r < D, A r)
    (hB : ∃ r < D, ∃ r' < D, r ≠ r' ∧ B r ∧ B r')
    (hK5 : ¬ ∃ i j k, i < j ∧ j < k ∧ k < D ∧ A i ∧ B i ∧ A j ∧ B j ∧ A k ∧ B k)
    (hK33a : ¬ ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < D ∧ A i ∧ B j ∧ A k ∧ B l)
    (hK33b : ¬ ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < D ∧ B i ∧ A j ∧ B k ∧ A l) :
    ∃ s < D, ∃ L, 1 ≤ L ∧ L ≤ D ∧ ∀ q < D,
      (q < L → A ((s + q) % D)) ∧ (0 < q → q + 1 < L → ¬ B ((s + q) % D)) ∧
        (L ≤ q → ¬ A ((s + q) % D)) := by
  classical
  obtain ⟨r₁, hr₁, hAr₁⟩ := hA
  have hD : 0 < D := by omega
  have hmodlt : ∀ n, n % D < D := fun n => Nat.mod_lt n hD
  by_cases hpure : ∃ r₀ < D, B r₀ ∧ ¬ A r₀
  · -- a position labelled `B` only: measure from it
    obtain ⟨r₀, hr₀, hBr₀, hAr₀⟩ := hpure
    let A' : ℕ → Prop := fun q => A ((r₀ + q) % D)
    let B' : ℕ → Prop := fun q => B ((r₀ + q) % D)
    have hex : ∃ q, q < D ∧ A' q := by
      refine ⟨(r₁ + (D - r₀)) % D, hmodlt _, ?_⟩
      change A ((r₀ + (r₁ + (D - r₀)) % D) % D)
      rwa [Nat.add_mod_mod, show r₀ + (r₁ + (D - r₀)) = r₁ + D by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hr₁]
    set lo := Nat.find hex with hlo
    obtain ⟨hloD, hAlo⟩ := Nat.find_spec hex
    have hlomin : ∀ q < lo, ¬ (q < D ∧ A' q) := fun q hq => Nat.find_min hex hq
    set hi := Nat.findGreatest A' (D - 1) with hhi
    have hAhi : A' hi := Nat.findGreatest_spec (m := lo) (by omega) hAlo
    have hlohi : lo ≤ hi := Nat.le_findGreatest (by omega) hAlo
    have hhiD : hi < D := lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
    have hhimax : ∀ q, hi < q → q < D → ¬ A' q := fun q h1 h2 =>
      Nat.findGreatest_is_greatest h1 (by omega)
    have hlo0 : 0 < lo := by
      rcases Nat.eq_zero_or_pos lo with h | h
      · exfalso
        have h0 : A' 0 := by rw [← h]; exact hAlo
        apply hAr₀
        simpa [A', Nat.mod_eq_of_lt hr₀] using h0
      · exact h
    -- the interior is labelled `A` only
    have hint : ∀ q, lo < q → q < hi → A' q ∧ ¬ B' q := by
      intro q h1 h2
      have hB' : ¬ B' q := by
        intro hBq
        have hB0 : B ((r₀ + 0) % D) := by simpa [Nat.mod_eq_of_lt hr₀] using hBr₀
        rcases alternation_of_rotated hr₀ B A hlo0 h1 h2 hhiD hB0 hAlo hBq hAhi with h | h
        · exact hK33b h
        · exact hK33a h
      refine ⟨?_, hB'⟩
      rcases hcov _ (hmodlt (r₀ + q)) with h | h
      · exact h
      · exact absurd h hB'
    refine ⟨(r₀ + lo) % D, hmodlt _, hi - lo + 1, by omega, by omega, fun q hq => ?_⟩
    have hpos : ((r₀ + lo) % D + q) % D = (r₀ + (lo + q) % D) % D := by
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    rw [hpos]
    have hq' : (lo + q) % D = if lo + q < D then lo + q else lo + q - D := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun hqL => ?_, fun hq0 hqL => ?_, fun hqL => ?_⟩
    · have hlt : lo + q < D := by omega
      rw [hq', ite_eq_left hlt]
      rcases Nat.lt_or_ge lo (lo + q) with h | h
      · rcases Nat.lt_or_ge (lo + q) hi with h' | h'
        · exact (hint _ h h').1
        · have : lo + q = hi := by omega
          rw [this]
          exact hAhi
      · have : lo + q = lo := by omega
        rw [this]
        exact hAlo
    · have hlt : lo + q < D := by omega
      rw [hq', ite_eq_left hlt]
      exact (hint _ (by omega) (by omega)).2
    · split_ifs at hq' with h
      · rw [hq']
        exact hhimax _ (by omega) h
      · rw [hq']
        exact fun hA' => hlomin _ (by omega) ⟨by omega, hA'⟩
  · -- every `B`-position is also an `A`-position
    push Not at hpure
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12, hBb₁, hBb₂⟩ := hB
    have hexB : ∃ q, q < D ∧ B q := ⟨b₁, hb₁, hBb₁⟩
    set p := Nat.find hexB with hp
    obtain ⟨hpD, hBp⟩ := Nat.find_spec hexB
    have hpmin : ∀ q < p, ¬ (q < D ∧ B q) := fun q hq => Nat.find_min hexB hq
    set t := Nat.findGreatest B (D - 1) with ht
    have hBt : B t := Nat.findGreatest_spec (m := b₁) (by omega) hBb₁
    have htD : t < D := lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
    have htmax : ∀ q, t < q → q < D → ¬ B q := fun q h1 h2 =>
      Nat.findGreatest_is_greatest h1 (by omega)
    have hpt : p < t := by
      have h1 : p ≤ b₁ := Nat.find_min' hexB ⟨hb₁, hBb₁⟩
      have h2 : p ≤ b₂ := Nat.find_min' hexB ⟨hb₂, hBb₂⟩
      have h3 : b₁ ≤ t := Nat.le_findGreatest (by omega) hBb₁
      have h4 : b₂ ≤ t := Nat.le_findGreatest (by omega) hBb₂
      omega
    -- no third `B`-position
    have hmid : ∀ q, p < q → q < t → ¬ B q := by
      intro q h1 h2 hBq
      exact hK5 ⟨p, q, t, h1, h2, htD, hpure p hpD hBp, hBp, hpure q (by omega) hBq, hBq,
        hpure t htD hBt, hBt⟩
    have hAall : ∀ q < D, A q := by
      intro q hq
      rcases hcov q hq with h | h
      · exact h
      · exact hpure q hq h
    have hnotB : ∀ q < D, q ≠ p → q ≠ t → ¬ B q := by
      intro q hq hqp hqt hBq
      rcases Nat.lt_or_ge q p with h | h
      · exact hpmin q h ⟨hq, hBq⟩
      rcases Nat.lt_or_ge t q with h' | h'
      · exact htmax q h' hq hBq
      exact hmid q (by omega) (by omega) hBq
    by_cases hadj : t = p + 1
    · refine ⟨t, htD, D, by omega, le_rfl, fun q hq => ⟨fun _ => hAall _ (hmodlt _),
        fun hq0 hqL => hnotB _ (hmodlt _) ?_ ?_, fun h => absurd hq (by omega)⟩⟩
      · intro h
        rcases Nat.lt_or_ge (t + q) D with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h
          omega
        · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at h
          omega
      · intro h
        rcases Nat.lt_or_ge (t + q) D with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h
          omega
        · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at h
          omega
    by_cases hends : p = 0 ∧ t = D - 1
    · refine ⟨0, hD, D, by omega, le_rfl, fun q hq => ⟨fun _ => hAall _ (hmodlt _),
        fun hq0 hqL => hnotB _ (hmodlt _) ?_ ?_, fun h => absurd hq (by omega)⟩⟩
      · rw [Nat.zero_add, Nat.mod_eq_of_lt hq]
        omega
      · rw [Nat.zero_add, Nat.mod_eq_of_lt hq]
        omega
    · exfalso
      have hp1 : ¬ B (p + 1) := hmid _ (by omega) (by omega)
      rcases Nat.lt_or_ge t (D - 1) with h | h
      · exact hK33b ⟨p, p + 1, t, D - 1, by omega, by omega, by omega, by omega, hBp,
          hAall _ (by omega), hBt, hAall _ (by omega)⟩
      · have hp0 : 0 < p := by omega
        exact hK33a ⟨0, p, p + 1, t, hp0, by omega, by omega, htD, hAall _ hD, hBp,
          hAall _ (by omega), hBt⟩

end MetaMathlibExt.FourColor
