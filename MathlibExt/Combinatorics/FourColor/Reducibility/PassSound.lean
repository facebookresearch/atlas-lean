/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.Kempe
public import MathlibExt.Combinatorics.FourColor.Reducibility.Bits
import Mathlib.Tactic

/-!
# Semantics of the coverage pass

Bit-level meaning of the chord closures and of the matching programs run by the coverage pass of
the reducibility check (`Kempe.pass`): a chord closure is the union of a group vector with its
image under toggling one or two in-slot bits, and a bit set in the result of a matching program
is set in the iterated chord closure of each of its leaves.

## Main results

* `MetaMathlibExt.FourColor.Kempe.testBit_chord`: bits of a chord closure.
* `MetaMathlibExt.FourColor.Kempe.testBit_closure'`: bits of an iterated chord closure.
* `MetaMathlibExt.FourColor.Kempe.testBit_run`: a bit set in the result of a matching program is
  set in the iterated chord closure of every leaf it reaches.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Kempe

open Nat Trace3

/-- **Bits of local-bit masks**: if `2 ^ (s + 1)` divides `w`, bit `j` of `lmask w s` is set iff
`j < w` and bit `s` of `j` is set. -/
theorem testBit_lmask {w s : ℕ} (hw : 2 ^ (s + 1) ∣ w) (j : ℕ) :
    (lmask w s).testBit j = (decide (j < w) && j.testBit s) := by
  obtain ⟨m, rfl⟩ := hw
  have hpat : (2 ^ 2 ^ s - 1) <<< 2 ^ s < 2 ^ (2 * 2 ^ s) := by
    rw [Nat.shiftLeft_eq, two_mul, Nat.pow_add, Nat.mul_comm (2 ^ 2 ^ s)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) (by norm_num))
      (Nat.two_pow_pos _)
  have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
  unfold lmask
  rw [h2, Bits.testBit_periodic (by positivity) hpat, Bits.testBit_shiftLeft_two_pow_sub_one]
  congr 1
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hr : j % (2 * 2 ^ s) / 2 ^ s = j / 2 ^ s % 2 := by
    rw [Nat.mul_comm, Nat.mod_mul_right_div_self]
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  have hlt : j % (2 * 2 ^ s) < 2 * 2 ^ s := Nat.mod_lt _ (by positivity)
  rw [← hr, ← Bool.decide_and, decide_eq_decide]
  set r := j % (2 * 2 ^ s)
  constructor
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))
    · exact (Nat.le_div_iff_mul_le hp).mpr (by omega)
  · intro h
    have h1 := Nat.div_mul_le_self r (2 ^ s)
    have h2 := Nat.lt_mul_div_succ r hp
    rw [h] at h1 h2
    omega

theorem testBit_of_lt_two_pow {y w : ℕ} (hy : y < 2 ^ w) {i : ℕ} (hi : w ≤ i) :
    y.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hi))

theorem testBit_sub_two_pow_self {j s : ℕ} (hj : 2 ^ s ≤ j) :
    (j - 2 ^ s).testBit s = !j.testBit s := by
  have := Nat.testBit_two_pow_add_eq (j - 2 ^ s) s
  rw [Nat.add_sub_cancel' hj] at this
  rw [this, Bool.not_not]

/-- **Bits of a single toggle**: on a vector of width `w` (a multiple of `2 ^ (s + 1)`), `tog`
with the local-bit mask of `s` reads bit `j ^^^ 2 ^ s` at bit `j`. -/
theorem testBit_tog {w s : ℕ} (hw : 2 ^ (s + 1) ∣ w) {y : ℕ} (hy : y < 2 ^ w) (j : ℕ) :
    (tog (lmask w s) (2 ^ s) y).testBit j = y.testBit (j ^^^ 2 ^ s) := by
  unfold tog
  simp only [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_xor, testBit_lmask hw]
  rw [Bits.xor_two_pow, Nat.testBit_two_pow_add_eq]
  by_cases hb : j.testBit s
  · have hle : 2 ^ s ≤ j := Nat.ge_two_pow_of_testBit hb
    simp [hb, hle, testBit_sub_two_pow_self hle]
  · simp only [hb, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    have h4 : y.testBit (2 ^ s + j) = true → 2 ^ s + j < w := fun h => by
      by_contra hc; rw [testBit_of_lt_two_pow hy (by omega)] at h; exact absurd h (by simp)
    rw [Nat.add_comm j (2 ^ s)]
    by_cases hle : 2 ^ s ≤ j
    · have h1 := testBit_sub_two_pow_self hle
      simp only [hb, Bool.not_false] at h1
      have h5 : ¬ (j - 2 ^ s < w) → y.testBit (j - 2 ^ s) = false := fun h =>
        testBit_of_lt_two_pow hy (by omega)
      cases ha : y.testBit (2 ^ s + j) <;> cases hc : y.testBit (j - 2 ^ s) <;>
        by_cases hw1 : j - 2 ^ s < w <;> simp_all
    · simp only [hle, decide_false, Bool.false_and, Bool.or_false]
      cases ha : y.testBit (2 ^ s + j) <;> simp_all

theorem tog_lt {w s : ℕ} (hw : 2 ^ (s + 1) ∣ w) {y : ℕ} (hy : y < 2 ^ w) :
    tog (lmask w s) (2 ^ s) y < 2 ^ w := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_tog hw hy, Bits.xor_two_pow]
  have hdvd : 2 ^ s ∣ w := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ s)) hw
  split_ifs with h
  · apply testBit_of_lt_two_pow hy
    -- `i ≥ w` with bit `s` set: `i - 2 ^ s ≥ w` since `w` is a multiple of `2 ^ (s + 1)`
    by_contra hc
    push Not at hc
    obtain ⟨m, rfl⟩ := hw
    have h1 : i / 2 ^ s % 2 = 1 := by rw [Nat.testBit_eq_decide_div_mod_eq] at h; simpa using h
    have h2 : i / 2 ^ s = 2 * m := by
      have hp := Nat.two_pow_pos s
      have e : 2 ^ (s + 1) * m = 2 ^ s * (2 * m) := by rw [Nat.pow_succ]; ring
      rw [e] at hi hc
      apply le_antisymm
      · have e2 : (2 * m).succ * 2 ^ s = 2 ^ s * (2 * m) + 2 ^ s := by rw [Nat.succ_mul]; ring
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))
      · exact (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact hi)
    omega
  · exact testBit_of_lt_two_pow hy (by omega)

/-- The in-slot index mask toggled by the chord closure `(p, q)` on `k` local edges:
`2 ^ p` when `q` is the last edge `k - 1` (whose colour bit is implicit), `2 ^ p xor 2 ^ q`
otherwise. -/
def cmask (k p q : ℕ) : ℕ := if q + 1 = k then 2 ^ p else 2 ^ p ^^^ 2 ^ q

/-- **Bits of a chord closure**: for `p < q < k` with `2 ^ (k - 1)` dividing `w` and `y < 2 ^ w`,
bit `j` of `chord w k p q y` is bit `j` or bit `j xor cmask k p q` of `y`. -/
theorem testBit_chord {w k p q y : ℕ} (hpq : p < q) (hq : q < k) (hw : 2 ^ (k - 1) ∣ w)
    (hy : y < 2 ^ w) (j : ℕ) :
    (chord w k p q y).testBit j = (y.testBit j || y.testBit (j ^^^ cmask k p q)) := by
  have hdp : 2 ^ (p + 1) ∣ w := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hw
  unfold chord cmask
  split_ifs with h
  · simp [Nat.testBit_or, testBit_tog hdp hy]
  · have hdq : 2 ^ (q + 1) ∣ w := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hw
    simp only [Nat.testBit_or, testBit_tog hdq (tog_lt hdp hy), testBit_tog hdp hy]
    rw [Nat.xor_assoc, Nat.xor_comm (2 ^ q)]

theorem chord_lt {w k p q y : ℕ} (hpq : p < q) (hq : q < k) (hw : 2 ^ (k - 1) ∣ w)
    (hy : y < 2 ^ w) : chord w k p q y < 2 ^ w := by
  have hdp : 2 ^ (p + 1) ∣ w := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hw
  unfold chord
  split_ifs with h
  · exact Nat.or_lt_two_pow hy (tog_lt hdp hy)
  · have hdq : 2 ^ (q + 1) ∣ w := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hw
    exact Nat.or_lt_two_pow hy (tog_lt hdq (tog_lt hdp hy))

/-- **Iterated chord closure**: apply the chord closures of `μ` in order. -/
def closure' (w k : ℕ) (μ : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  μ.foldl (fun y c => chord w k c.1 c.2 y) x

/-- **Valid chords**: every chord `(p, q)` of `μ` has `p < q < k`. -/
def ValidChords (k : ℕ) (μ : List (ℕ × ℕ)) : Prop := ∀ c ∈ μ, c.1 < c.2 ∧ c.2 < k

/-- **Toggle masks of a chord list**: the xors of the chord masks of the sublists of `μ`:
`toggles k [] = [0]`, `toggles k (c :: μ) = toggles k μ ++ (toggles k μ).map (· ^^^ cmask c)`. -/
def toggles (k : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [0]
  | c :: μ => toggles k μ ++ (toggles k μ).map (· ^^^ cmask k c.1 c.2)

theorem closure'_lt {w k : ℕ} {μ : List (ℕ × ℕ)} (hμ : ValidChords k μ) (hw : 2 ^ (k - 1) ∣ w)
    {x : ℕ} (hx : x < 2 ^ w) : closure' w k μ x < 2 ^ w := by
  induction μ generalizing x with
  | nil => exact hx
  | cons c μ ih =>
    simp only [closure', List.foldl_cons]
    have hc := hμ c List.mem_cons_self
    exact ih (fun d hd => hμ d (List.mem_cons_of_mem _ hd)) (chord_lt hc.1 hc.2 hw hx)

/-- **Bits of an iterated chord closure**: bit `j` is set iff bit `j xor m` of `x` is set for some
toggle mask `m` of the chords. -/
theorem testBit_closure' {w k : ℕ} {μ : List (ℕ × ℕ)} (hμ : ValidChords k μ)
    (hw : 2 ^ (k - 1) ∣ w) {x : ℕ} (hx : x < 2 ^ w) (j : ℕ) :
    (closure' w k μ x).testBit j = true ↔ ∃ m ∈ toggles k μ, x.testBit (j ^^^ m) = true := by
  induction μ generalizing x j with
  | nil => simp [closure', toggles]
  | cons c μ ih =>
    have hc := hμ c List.mem_cons_self
    have hμ' : ValidChords k μ := fun d hd => hμ d (List.mem_cons_of_mem _ hd)
    simp only [closure', List.foldl_cons]
    rw [show μ.foldl (fun y c => chord w k c.1 c.2 y) (chord w k c.1 c.2 x) =
      closure' w k μ (chord w k c.1 c.2 x) from rfl, ih hμ' (chord_lt hc.1 hc.2 hw hx)]
    simp only [testBit_chord hc.1 hc.2 hw hx, Bool.or_eq_true, toggles, List.mem_append,
      List.mem_map]
    constructor
    · rintro ⟨m, hm, h | h⟩
      · exact ⟨m, Or.inl hm, h⟩
      · exact ⟨m ^^^ cmask k c.1 c.2, Or.inr ⟨m, hm, rfl⟩, by rwa [← Nat.xor_assoc]⟩
    · rintro ⟨m, hm | ⟨m', hm', rfl⟩, h⟩
      · exact ⟨m, hm, Or.inl h⟩
      · exact ⟨m', hm', Or.inr (by rwa [Nat.xor_assoc])⟩

/-- **Leaves of a matching program**: the chord lists closed by instruction `1` when `run`
executes the program symbolically on chord lists (instruction `3 + 16 p + q` appends `(p, q)` to
the top list); `leaves prog st acc` adds them to `acc`. -/
def leaves : List ℕ → List (List (ℕ × ℕ)) → List (List (ℕ × ℕ)) → List (List (ℕ × ℕ))
  | [], _, acc => acc
  | i :: is, st, acc =>
    match i, st with
    | 0, μ :: st' => leaves is (μ :: μ :: st') acc
    | 1, μ :: st' => leaves is st' (μ :: acc)
    | 2, _ :: st' => leaves is st' acc
    | c + 3, μ :: st' => leaves is ((μ ++ [(c / 16, c % 16)]) :: st') acc
    | _, _ => leaves is st acc

/-- **Valid programs**: every chord instruction `3 + 16 p + q` has `p < q < k` and `q < 16`. -/
def ValidProg (k : ℕ) (prog : List ℕ) : Prop :=
  ∀ i ∈ prog, 3 ≤ i → (i - 3) / 16 < (i - 3) % 16 ∧ (i - 3) % 16 < k

theorem run_acc {w k j : ℕ} : ∀ (prog : List ℕ) (st : List ℕ) (acc : ℕ),
    (run w k prog st acc).testBit j = true → acc.testBit j = true := by
  intro prog
  induction prog with
  | nil => intro st acc h; exact h
  | cons i is ih =>
    intro st acc h
    rcases st with _ | ⟨x, st⟩ <;> rcases i with _ | _ | _ | c <;> simp only [run] at h <;>
      first
      | exact ih _ _ h
      | (have := ih _ _ h; simp only [Nat.testBit_and, Bool.and_eq_true] at this; exact this.1)

/-- **What a matching program computes**: if bit `j` of the result is set then, for every leaf
`μ` reached by the program (beyond the leaves `L` already collected), bit `j` of the iterated
closure of `x` by `μ` is set. -/
theorem testBit_run {w k x : ℕ} (j : ℕ) :
    ∀ (prog : List ℕ), ValidProg k prog → ∀ (st : List (List (ℕ × ℕ))),
      (∀ μ ∈ st, ValidChords k μ) → ∀ (acc : ℕ) (L : List (List (ℕ × ℕ))),
      (run w k prog (st.map fun μ => closure' w k μ x) acc).testBit j = true →
      ∀ μ ∈ leaves prog st L, μ ∈ L ∨ (closure' w k μ x).testBit j = true := by
  intro prog
  induction prog with
  | nil => intro _ st _ acc L _ μ hμ; exact Or.inl hμ
  | cons i is ih =>
    intro hprog st hst acc L hrun μ hμ
    have hprog' : ValidProg k is := fun i' hi' => hprog i' (List.mem_cons_of_mem _ hi')
    rcases st with _ | ⟨μ₀, st⟩
    · rcases i with _ | _ | _ | c <;> simp only [run, leaves, List.map_nil] at hrun hμ <;>
        exact ih hprog' [] (by simp) acc L hrun μ hμ
    · have hμ₀ := hst μ₀ List.mem_cons_self
      have hst' : ∀ ν ∈ st, ValidChords k ν := fun ν hν => hst ν (List.mem_cons_of_mem _ hν)
      rcases i with _ | _ | _ | c
      · simp only [run, leaves, List.map_cons] at hrun hμ
        exact ih hprog' (μ₀ :: μ₀ :: st) (by simp_all) acc L
          (by simpa using hrun) μ hμ
      · simp only [run, leaves, List.map_cons] at hrun hμ
        rcases ih hprog' st hst' _ (μ₀ :: L) hrun μ hμ with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · right
            have := run_acc _ _ _ hrun
            simp only [Nat.testBit_and, Bool.and_eq_true] at this
            exact this.2
          · exact Or.inl h
        · exact Or.inr h
      · simp only [run, leaves, List.map_cons] at hrun hμ
        exact ih hprog' st hst' acc L hrun μ hμ
      · simp only [run, leaves, List.map_cons] at hrun hμ
        have hc := hprog (c + 3) List.mem_cons_self (by omega)
        simp only [Nat.add_sub_cancel] at hc
        have hv : ValidChords k (μ₀ ++ [(c / 16, c % 16)]) := by
          intro d hd
          rcases List.mem_append.mp hd with hd | hd
          · exact hμ₀ d hd
          · rw [List.mem_singleton] at hd; subst hd; exact hc
        refine ih hprog' ((μ₀ ++ [(c / 16, c % 16)]) :: st)
          (fun ν hν => by
            rcases List.mem_cons.mp hν with rfl | hν
            · exact hv
            · exact hst' ν hν) acc L ?_ μ hμ
        simpa [closure', List.foldl_append] using hrun

end Kempe

end MetaMathlibExt.FourColor
