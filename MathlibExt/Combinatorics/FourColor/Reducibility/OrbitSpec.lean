/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.Trace3Spec
import Mathlib.Tactic

/-!
# Semantics of the colour-permutation closure

`Kempe.swapColors D a b` exchanges the digit values `a` and `b` in every base-3 digit of every
index, so each trace it produces is the image of an old trace under the colour transposition
`ofDigit a ↔ ofDigit b`. Hence every trace of the closure `Kempe.orbit` is a colour permutation
of a trace of its argument, on the shortened bitsets of `Trace3.tracesB` too (the last colour is
the sum of the others, and edge permutations are additive).

## Main results

* `MetaMathlibExt.FourColor.Kempe.testBit_swapColors`: set bits of `swapColors` are digitwise
  value swaps of set bits of its argument.
* `MetaMathlibExt.FourColor.Kempe.tracesB_orbit`: traces of `orbit (n - 1) x` are colour
  permutations of traces of `x`.
* `MetaMathlibExt.FourColor.Kempe.tracesB_subset_orbit`: the closure contains the traces of `x`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Kempe

open Trace3 Color EdgePerm

/-- **Exchanging two digit values**: `swapVal a b d` is `b` if `d = a`, `a` if `d = b`, and `d`
otherwise. -/
def swapVal (a b d : ℕ) : ℕ := if d = a then b else if d = b then a else d

theorem swapVal_swapVal {a b : ℕ} (hab : a ≠ b) (d : ℕ) : swapVal a b (swapVal a b d) = d := by
  unfold swapVal; split_ifs <;> omega

theorem swapVal_lt {a b d : ℕ} (ha : a < 3) (hb : b < 3) (hd : d < 3) : swapVal a b d < 3 := by
  unfold swapVal; split_ifs <;> assumption

/-- **One digit of `swapColors`**: exchange the values `a` and `b` of digit `q` in every index,
`(x ^^^ xa ^^^ xb) ||| (xa <<< (b - a) 3^q) ||| (xb >>> (b - a) 3^q)` with `xa`, `xb` the entries
of `x` whose digit `q` is `a`, `b`. -/
def swapColorsStep (D a b x q : ℕ) : ℕ :=
  (x ^^^ (x &&& dmask D q a) ^^^ (x &&& dmask D q b)) |||
    ((x &&& dmask D q a) <<< ((b - a) * 3 ^ q)) ||| ((x &&& dmask D q b) >>> ((b - a) * 3 ^ q))

theorem swapColors_eq (D a b x : ℕ) :
    swapColors D a b x = (List.range D).foldl (swapColorsStep D a b) x := rfl

theorem testBit_swapColorsStep {D q a b y j : ℕ} (hq : q < D) (hab : a < b) (hb : b < 3)
    (hj : j < 3 ^ D) (h : (swapColorsStep D a b y q).testBit j = true) :
    y.testBit (setDigit j q (swapVal a b (j / 3 ^ q % 3))) = true := by
  have ha : a < 3 := by omega
  unfold swapColorsStep at h
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Bits.testBit_dmask hq ha,
    Bits.testBit_dmask hq hb, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hj, decide_true,
    Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hk : (b - a) * 3 ^ q + a * 3 ^ q = b * 3 ^ q := by rw [← Nat.add_mul]; congr 1; omega
  rcases h with (h | ⟨hkj, hy, -, hd⟩) | ⟨hy, -, hd⟩
  · by_cases hda : j / 3 ^ q % 3 = a
    · simp [hda, show a ≠ b by omega] at h
    · by_cases hdb : j / 3 ^ q % 3 = b
      · simp [hdb, show b ≠ a by omega] at h
      · simp only [hda, hdb, decide_false, Bool.and_false, Bool.xor_false] at h
        rw [swapVal, ite_eq_right hda, ite_eq_right hdb, setDigit_self]
        exact h
  · generalize hi : j - (b - a) * 3 ^ q = i at hy hd
    have e := (move1 (j := j) (c := b) hd rfl rfl).1 (by omega)
    have hdj : j / 3 ^ q % 3 = b := by rw [e, digit_setDigit hb, ite_eq_left rfl]
    rw [hdj, swapVal, ite_eq_right (by omega), ite_eq_left rfl]
    subst e
    rw [setDigit_setDigit hb, ← hd, setDigit_self]
    exact hy
  · generalize hi : (b - a) * 3 ^ q + j = i at hy hd
    have e := (move1 (j := j) (c := a) hd rfl rfl).1 (by omega)
    have hdj : j / 3 ^ q % 3 = a := by rw [e, digit_setDigit ha, ite_eq_left rfl]
    rw [hdj, swapVal, ite_eq_left rfl]
    subst e
    rw [setDigit_setDigit ha, ← hd, setDigit_self]
    exact hy

theorem testBit_swapColors {D a b x j : ℕ} (hab : a < b) (hb : b < 3) (hj : j < 3 ^ D)
    (h : (swapColors D a b x).testBit j = true) :
    ∃ i < 3 ^ D, x.testBit i = true ∧ ∀ p < D, j / 3 ^ p % 3 = swapVal a b (i / 3 ^ p % 3) := by
  have ha : a < 3 := by omega
  rw [swapColors_eq] at h
  have key : ∀ k ≤ D, ∀ j < 3 ^ D, ((List.range k).foldl (swapColorsStep D a b) x).testBit j →
      ∃ i < 3 ^ D, x.testBit i = true ∧ ∀ p < D,
        j / 3 ^ p % 3 = if p < k then swapVal a b (i / 3 ^ p % 3) else i / 3 ^ p % 3 := by
    intro k
    induction k with
    | zero => intro _ j hj h; exact ⟨j, hj, h, fun p _ => by simp⟩
    | succ k ih =>
      intro hk j hj h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      have h' := testBit_swapColorsStep (by omega) hab hb hj h
      have hd3 := swapVal_lt ha hb (digit_lt_three j k)
      obtain ⟨i, hi, hx, hdig⟩ := ih (by omega) _ (setDigit_lt hj (by omega) hd3) h'
      refine ⟨i, hi, hx, fun p hp => ?_⟩
      have hp' := hdig p hp
      rw [digit_setDigit hd3] at hp'
      rcases lt_trichotomy p k with hpk | rfl | hpk
      · rw [ite_eq_right (by omega : p ≠ k), ite_eq_left hpk] at hp'
        rw [hp', ite_eq_left (by omega)]
      · rw [ite_eq_left rfl, ite_eq_right (lt_irrefl p)] at hp'
        rw [ite_eq_left (Nat.lt_succ_self p), ← hp', swapVal_swapVal (by omega)]
      · rw [ite_eq_right (by omega : p ≠ k), ite_eq_right (by omega : ¬ p < k)] at hp'
        rw [hp', ite_eq_right (by omega)]
  obtain ⟨i, hi, hx, hdig⟩ := key D le_rfl j hj h
  exact ⟨i, hi, hx, fun p hp => by rw [hdig p hp, ite_eq_left hp]⟩

/-- **Colour-permutation cover**: every set bit `t < 3 ^ D` of `y` is, digitwise, the image under
some edge permutation `g` of a set bit of `x`. -/
def PermCover (D x y : ℕ) : Prop :=
  ∀ t < 3 ^ D, y.testBit t = true → ∃ g : EdgePerm, ∃ i < 3 ^ D, x.testBit i = true ∧
    ∀ p < D, ofDigit (t / 3 ^ p % 3) = g (ofDigit (i / 3 ^ p % 3))

theorem PermCover.refl (D x : ℕ) : PermCover D x x := fun t ht h =>
  ⟨e123, t, ht, h, fun _ _ => rfl⟩

theorem PermCover.or {D x y z : ℕ} (hy : PermCover D x y) (hz : PermCover D x z) :
    PermCover D x (y ||| z) := fun t ht h => by
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hy t ht h
  · exact hz t ht h

theorem PermCover.trans {D x y z : ℕ} (hxy : PermCover D x y) (hyz : PermCover D y z) :
    PermCover D x z := fun t ht h => by
  obtain ⟨g, i, hi, hy, hg⟩ := hyz t ht h
  obtain ⟨g', i', hi', hx, hg'⟩ := hxy i hi hy
  obtain ⟨k, hk⟩ := exists_comp g g'
  exact ⟨k, i', hi', hx, fun p hp => by rw [hg p hp, hg' p hp, hk]⟩

theorem PermCover.swap {D b : ℕ} (hb : b = 1 ∨ b = 2) (x : ℕ) :
    PermCover D x (swapColors D 0 b x) := fun t ht h => by
  obtain ⟨i, hi, hx, hdig⟩ := testBit_swapColors (by omega) (by omega) ht h
  refine ⟨if b = 1 then e213 else e321, i, hi, hx, fun p hp => ?_⟩
  rw [hdig p hp]
  have := digit_lt_three i p
  rcases hb with rfl | rfl <;> interval_cases (i / 3 ^ p % 3) <;> rfl

theorem permCover_orbit (D x : ℕ) : PermCover D x (orbit D x) := by
  have h1 : PermCover D x (x ||| swapColors D 0 1 x) := (PermCover.refl D x).or (.swap (by simp) x)
  have h2 := h1.trans ((PermCover.refl D _).or (PermCover.swap (b := 2) (by simp) _))
  exact h2.trans ((PermCover.refl D _).or (PermCover.swap (b := 1) (by simp) _))

/-- **Colour-permutation closure on shortened bitsets**: every trace represented by
`orbit (n - 1) x` is a colour permutation of a trace represented by `x`. -/
theorem tracesB_orbit {n x : ℕ} (_hn : 2 ≤ n) :
    ∀ et ∈ Trace3.tracesB n (orbit (n - 1) x),
      ∃ g : EdgePerm, ∃ et' ∈ Trace3.tracesB n x, et = permt g et' := by
  rintro _ ⟨t, ht, hb, hne, rfl⟩
  obtain ⟨g, i, hi, hx, hg⟩ := permCover_orbit (n - 1) x t ht hb
  have hdec : decode (List.range (n - 1)) t = permt g (decode (List.range (n - 1)) i) := by
    unfold decode permt
    rw [List.map_map]
    exact List.map_congr_left fun p hp => hg p (List.mem_range.1 hp)
  refine ⟨g, _, ⟨i, hi, hx, fun h0 => hne ?_, rfl⟩, ?_⟩
  · rw [hdec, sumt_permt, h0, permc_c0]
  · rw [decodeB, decodeB, hdec, permt_append, sumt_permt]
    rfl

/-- **The colour-permutation closure contains its argument**:
`tracesB n x ⊆ tracesB n (orbit (n - 1) x)`. -/
theorem tracesB_subset_orbit (n x : ℕ) :
    Trace3.tracesB n x ⊆ Trace3.tracesB n (orbit (n - 1) x) := by
  rintro _ ⟨t, ht, hb, hne, rfl⟩
  refine ⟨t, ht, ?_, hne, rfl⟩
  simp only [orbit, Nat.testBit_or, hb, Bool.true_or]

end Kempe

end MetaMathlibExt.FourColor
