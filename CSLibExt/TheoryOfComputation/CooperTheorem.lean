/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.TheoryOfComputation.CooperNormalization
public import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cooper's theorem

Cooper's theorem for the formulas of `CSLibExt.TheoryOfComputation.CooperNormalization`, in the
distinguished variable `x` over the integers.

* Normalization. Let `φ` have positive divisors and let `m = φ.mult`. A literal whose coefficient
  `k` of `x` is nonzero is multiplied by `m / |k|`, which is positive since `|k|` divides `m`; this
  keeps an inequality, a divisibility literal and a negated one equivalent, and the coefficient of
  `x` becomes `±m`. The normalized literal therefore holds at `m * x` exactly when the literal holds
  at `x`, and the adjoined conjunct `m ∣ x` makes `x ↦ m * x` a bijection from the solutions of `φ`
  onto those of `φ.normalize`.
* Cooper's lemma. Let `ψ` be normalized with positive divisors. Then `ψ_{-∞}` agrees with `ψ` far
  to the left and has period `δ`. If `ψ(x)` holds and `x` lies in no interval `[l, l + δ)` with `l`
  a lower bound, then `ψ(x - δ)` holds. So if `ψ` holds at some point but at no `l + j` with
  `j < δ`, it holds arbitrarily far to the left, and `ψ_{-∞}` holds at the residue of that point
  modulo `δ`. Conversely, `ψ_{-∞}(j)` gives `ψ` at points far to the left that are congruent to `j`.

## Main results

* `cooper_theorem`: both statements. It keeps the name and the docstring of the wanted statement
  that it proves.

Source: T. Nipkow, *Linear quantifier elimination*, J. Automated Reasoning 45 (2010), 189–212,
numbering of the author's manuscript at <https://www21.in.tum.de/~nipkow/pubs/jar10.pdf> (the
version read): §6.1, pp. 16–17, for the atoms; §6.3, p. 18, for the scaling of one literal; and
§6.4, pp. 19–20, for the statement of Cooper's theorem and the normalization of a formula, both
on p. 19. Nipkow attributes the theorem to D. C. Cooper, *Theorem proving in arithmetic without
multiplication*, Machine Intelligence 7 (1972), as cited there. The proof is derived here.
-/

public section

namespace Cslib.Logic.CooperWanted

variable {n : ℕ}

/-! ### Least common multiples of lists -/

-- `L.foldl Nat.lcm a` is a multiple of `a` and of every element of `L`.
private theorem dvd_foldl_lcm (L : List ℕ) (a : ℕ) :
    a ∣ L.foldl Nat.lcm a ∧ ∀ b ∈ L, b ∣ L.foldl Nat.lcm a := by
  induction L generalizing a with
  | nil => simp
  | cons c L ih =>
    obtain ⟨h₁, h₂⟩ := ih (Nat.lcm a c)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨(Nat.dvd_lcm_left a c).trans h₁, (Nat.dvd_lcm_right a c).trans h₁, h₂⟩

-- Starting from a positive number, the least common multiple of positive numbers is positive.
private theorem foldl_lcm_pos (L : List ℕ) {a : ℕ} (ha : 0 < a) (hL : ∀ b ∈ L, 0 < b) :
    0 < L.foldl Nat.lcm a := by
  induction L generalizing a with
  | nil => simpa using ha
  | cons c L ih =>
    simp only [List.foldl_cons]
    exact ih (Nat.lcm_pos ha (hL c (by simp))) fun b hb => hL b (by simp [hb])

private theorem pos_of_mem_xCoeffAbs (φ : CooperFormula n) : ∀ b ∈ φ.xCoeffAbs, 0 < b := by
  induction φ with
  | tru => simp [CooperFormula.xCoeffAbs]
  | fls => simp [CooperFormula.xCoeffAbs]
  | lit l =>
    intro b hb
    simp only [CooperFormula.xCoeffAbs] at hb
    split_ifs at hb with h
    · simp at hb
    · rw [List.mem_singleton] at hb
      exact hb ▸ Int.natAbs_pos.2 h
  | conj φ ψ ihφ ihψ =>
    intro b hb
    rw [CooperFormula.xCoeffAbs, List.mem_append] at hb
    exact hb.elim (ihφ b) (ihψ b)
  | disj φ ψ ihφ ihψ =>
    intro b hb
    rw [CooperFormula.xCoeffAbs, List.mem_append] at hb
    exact hb.elim (ihφ b) (ihψ b)

private theorem pos_of_mem_divisors (φ : CooperFormula n) (h : φ.divisorsPos) :
    ∀ d ∈ φ.divisors, 0 < d := by
  induction φ with
  | tru => simp [CooperFormula.divisors]
  | fls => simp [CooperFormula.divisors]
  | lit l =>
    intro d hd
    cases l with
    | le i k ks => simp [CooperFormula.divisors] at hd
    | dvd e i k ks =>
      simp only [CooperFormula.divisors] at hd
      split_ifs at hd
      · simp at hd
      · rw [List.mem_singleton] at hd
        exact hd ▸ h
    | ndvd e i k ks =>
      simp only [CooperFormula.divisors] at hd
      split_ifs at hd
      · simp at hd
      · rw [List.mem_singleton] at hd
        exact hd ▸ h
  | conj φ ψ ihφ ihψ =>
    intro d hd
    rw [CooperFormula.divisors, List.mem_append] at hd
    exact hd.elim (ihφ h.1 d) (ihψ h.2 d)
  | disj φ ψ ihφ ihψ =>
    intro d hd
    rw [CooperFormula.divisors, List.mem_append] at hd
    exact hd.elim (ihφ h.1 d) (ihψ h.2 d)

/-! ### Normalization -/

-- The factor `m / |k|` that scales a coefficient `k ≠ 0` of `x`, when `|k|` divides `m > 0`: it
-- is positive, and it turns `k` into `sign k * m`.
private theorem scale_factor {m : ℕ} {k : ℤ} (hm : 0 < m) (hk : k ≠ 0) (hkm : k.natAbs ∣ m) :
    0 < m / k.natAbs ∧ ((m / k.natAbs : ℕ) : ℤ) * k = k.sign * m := by
  refine ⟨Nat.div_pos (Nat.le_of_dvd hm hkm) (Int.natAbs_pos.2 hk), ?_⟩
  have hmul : m / k.natAbs * k.natAbs = m := Nat.div_mul_cancel hkm
  calc ((m / k.natAbs : ℕ) : ℤ) * k = ((m / k.natAbs : ℕ) : ℤ) * (k.sign * k.natAbs) := by
        rw [Int.sign_mul_natAbs]
    _ = k.sign * ((m / k.natAbs * k.natAbs : ℕ) : ℤ) := by push_cast; ring
    _ = k.sign * m := by rw [hmul]

private theorem sign_mul_ediv {m : ℕ} (hm : 0 < m) (k : ℤ) : k.sign * (m : ℤ) / m = k.sign :=
  Int.mul_ediv_cancel _ (by exact_mod_cast hm.ne')

private theorem sign_mem {k : ℤ} : k.sign ∈ ({1, -1, 0} : Finset ℤ) := by
  rcases Int.sign_trichotomy k with h | h | h <;> simp [h]

-- The sum `∑ j, ks j * ys j` scaled by `t`.
private theorem sum_scale (t : ℤ) (ks ys : Fin n → ℤ) :
    ∑ j, t * ks j * ys j = t * ∑ j, ks j * ys j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

-- One literal: its normalization for a modulus `m > 0` that its coefficient of `x` divides is
-- normalized, keeps a positive divisor positive, and holds at `m * x` exactly when the literal
-- holds at `x`.
private theorem lit_normalize_spec {m : ℕ} (hm : 0 < m) (ys : Fin n → ℤ) (l : CooperLiteral n)
    (hl : l.coeff ≠ 0 → l.coeff.natAbs ∣ m) :
    (CooperFormula.lit (l.normalize m)).normalized ∧
      ((CooperFormula.lit l).divisorsPos → (CooperFormula.lit (l.normalize m)).divisorsPos) ∧
      ∀ x, ((l.normalize m).eval ys (m * x) ↔ l.eval ys x) := by
  cases l with
  | le i k ks =>
    by_cases hk : k = 0
    · subst hk
      simp [CooperLiteral.normalize, CooperLiteral.toMult, CooperLiteral.coeff,
        CooperLiteral.substMult, CooperFormula.normalized, CooperFormula.divisorsPos,
        CooperLiteral.eval]
    · obtain ⟨ht, h⟩ := scale_factor hm hk (hl hk)
      simp only [CooperLiteral.normalize, CooperLiteral.toMult, CooperLiteral.coeff, hk,
        ↓reduceIte, CooperLiteral.scale, CooperLiteral.substMult, h, sign_mul_ediv hm,
        CooperFormula.normalized, CooperFormula.divisorsPos, CooperLiteral.eval]
      refine ⟨sign_mem, fun _ => trivial, fun x => ?_⟩
      rw [sum_scale, show k.sign * (m * x) = ((m / k.natAbs : ℕ) : ℤ) * (k * x) by
        rw [← mul_assoc, ← h]; ring, ← mul_add]
      exact mul_le_mul_iff_right₀ (by exact_mod_cast ht)
  | dvd d i k ks =>
    by_cases hk : k = 0
    · subst hk
      simp [CooperLiteral.normalize, CooperLiteral.toMult, CooperLiteral.coeff,
        CooperLiteral.substMult, CooperFormula.normalized, CooperFormula.divisorsPos,
        CooperLiteral.eval]
    · obtain ⟨ht, h⟩ := scale_factor hm hk (hl hk)
      simp only [CooperLiteral.normalize, CooperLiteral.toMult, CooperLiteral.coeff, hk,
        ↓reduceIte, CooperLiteral.scale, CooperLiteral.substMult, h, sign_mul_ediv hm,
        CooperFormula.normalized, CooperFormula.divisorsPos, CooperLiteral.eval]
      refine ⟨sign_mem, Nat.mul_pos ht, fun x => ?_⟩
      rw [sum_scale, show k.sign * (m * x) = ((m / k.natAbs : ℕ) : ℤ) * (k * x) by
        rw [← mul_assoc, ← h]; ring, Nat.cast_mul,
        show ((m / k.natAbs : ℕ) : ℤ) * i + ((m / k.natAbs : ℕ) : ℤ) * (k * x) +
          ((m / k.natAbs : ℕ) : ℤ) * ∑ j, ks j * ys j =
          ((m / k.natAbs : ℕ) : ℤ) * (i + k * x + ∑ j, ks j * ys j) by ring]
      exact mul_dvd_mul_iff_left (by exact_mod_cast ht.ne')
  | ndvd d i k ks =>
    by_cases hk : k = 0
    · subst hk
      simp [CooperLiteral.normalize, CooperLiteral.toMult, CooperLiteral.coeff,
        CooperLiteral.substMult, CooperFormula.normalized, CooperFormula.divisorsPos,
        CooperLiteral.eval]
    · obtain ⟨ht, h⟩ := scale_factor hm hk (hl hk)
      simp only [CooperLiteral.normalize, CooperLiteral.toMult, CooperLiteral.coeff, hk,
        ↓reduceIte, CooperLiteral.scale, CooperLiteral.substMult, h, sign_mul_ediv hm,
        CooperFormula.normalized, CooperFormula.divisorsPos, CooperLiteral.eval]
      refine ⟨sign_mem, Nat.mul_pos ht, fun x => ?_⟩
      rw [sum_scale, show k.sign * (m * x) = ((m / k.natAbs : ℕ) : ℤ) * (k * x) by
        rw [← mul_assoc, ← h]; ring, Nat.cast_mul,
        show ((m / k.natAbs : ℕ) : ℤ) * i + ((m / k.natAbs : ℕ) : ℤ) * (k * x) +
          ((m / k.natAbs : ℕ) : ℤ) * ∑ j, ks j * ys j =
          ((m / k.natAbs : ℕ) : ℤ) * (i + k * x + ∑ j, ks j * ys j) by ring]
      exact not_congr (mul_dvd_mul_iff_left (by exact_mod_cast ht.ne'))

-- Normalizing every literal for a modulus `m > 0` that every coefficient of `x` divides.
private theorem mapLiterals_normalize_spec {m : ℕ} (hm : 0 < m) (ys : Fin n → ℤ)
    (φ : CooperFormula n) (hφ : ∀ b ∈ φ.xCoeffAbs, b ∣ m) :
    (φ.mapLiterals (CooperLiteral.normalize m)).normalized ∧
      (φ.divisorsPos → (φ.mapLiterals (CooperLiteral.normalize m)).divisorsPos) ∧
      ∀ x, ((φ.mapLiterals (CooperLiteral.normalize m)).eval ys (m * x) ↔ φ.eval ys x) := by
  induction φ with
  | tru => simp [CooperFormula.mapLiterals, CooperFormula.normalized, CooperFormula.divisorsPos,
      CooperFormula.eval]
  | fls => simp [CooperFormula.mapLiterals, CooperFormula.normalized, CooperFormula.divisorsPos,
      CooperFormula.eval]
  | lit l =>
    refine lit_normalize_spec hm ys l fun hk => hφ _ ?_
    simp [CooperFormula.xCoeffAbs, hk]
  | conj φ ψ ihφ ihψ =>
    simp only [CooperFormula.xCoeffAbs, List.mem_append] at hφ
    obtain ⟨h₁, h₂, h₃⟩ := ihφ fun b hb => hφ b (.inl hb)
    obtain ⟨h₁', h₂', h₃'⟩ := ihψ fun b hb => hφ b (.inr hb)
    simp only [CooperFormula.mapLiterals, CooperFormula.normalized, CooperFormula.divisorsPos,
      CooperFormula.eval]
    exact ⟨⟨h₁, h₁'⟩, fun h => ⟨h₂ h.1, h₂' h.2⟩, fun x => and_congr (h₃ x) (h₃' x)⟩
  | disj φ ψ ihφ ihψ =>
    simp only [CooperFormula.xCoeffAbs, List.mem_append] at hφ
    obtain ⟨h₁, h₂, h₃⟩ := ihφ fun b hb => hφ b (.inl hb)
    obtain ⟨h₁', h₂', h₃'⟩ := ihψ fun b hb => hφ b (.inr hb)
    simp only [CooperFormula.mapLiterals, CooperFormula.normalized, CooperFormula.divisorsPos,
      CooperFormula.eval]
    exact ⟨⟨h₁, h₁'⟩, fun h => ⟨h₂ h.1, h₂' h.2⟩, fun x => or_congr (h₃ x) (h₃' x)⟩

-- The first statement of Cooper's theorem: the normalization.
private theorem normalize_spec (φ : CooperFormula n) (ys : Fin n → ℤ) (hdiv : φ.divisorsPos) :
    φ.normalize.normalized ∧ φ.normalize.divisorsPos ∧
      ((∃ x : ℤ, φ.eval ys x) ↔ (∃ x : ℤ, φ.normalize.eval ys x)) := by
  have hm : 0 < φ.mult := foldl_lcm_pos _ Nat.one_pos (pos_of_mem_xCoeffAbs φ)
  obtain ⟨hn, hd, he⟩ := mapLiterals_normalize_spec hm ys φ (dvd_foldl_lcm _ 1).2
  simp only [CooperFormula.normalize, CooperFormula.normalized, CooperFormula.divisorsPos,
    CooperFormula.eval]
  refine ⟨⟨hn, by simp [CooperLiteral.coeff]⟩, ⟨hd hdiv, hm⟩, ⟨fun ⟨x, hx⟩ => ?_, ?_⟩⟩
  · exact ⟨φ.mult * x, (he x).2 hx, by simp [CooperLiteral.eval]⟩
  · rintro ⟨x', hx', hdx⟩
    obtain ⟨x, rfl⟩ : (φ.mult : ℤ) ∣ x' := by simpa [CooperLiteral.eval] using hdx
    exact ⟨x, (he x).1 hx'⟩

/-! ### Cooper's lemma -/

-- A divisibility atom `d ∣ i + k * x + s` keeps its truth when `x` moves by a multiple `t` of `d`,
-- and for every `t` when `k = 0`.
private theorem dvd_shift {d : ℕ} {k t : ℤ} (h : k = 0 ∨ (d : ℤ) ∣ t) (i s x : ℤ) :
    (d : ℤ) ∣ i + k * (x + t) + s ↔ (d : ℤ) ∣ i + k * x + s := by
  rcases h with rfl | h
  · simp
  · rw [show i + k * (x + t) + s = i + k * x + s + k * t by ring]
    exact dvd_add_left (h.mul_left k)

-- The divisor of a divisibility literal in which `x` occurs divides every multiple of `δ`.
private theorem shift_of_divisors {d D : ℕ} {k : ℤ} (h : ∀ e ∈ (if k = 0 then [] else [d]), e ∣ D)
    (c : ℤ) : k = 0 ∨ (d : ℤ) ∣ c * D := by
  by_cases hk : k = 0
  · exact .inl hk
  · exact .inr ((Int.natCast_dvd_natCast.2 (h d (by simp [hk]))).mul_left c)

-- `ψ_{-∞}` is periodic with period `D`, when every divisor of `ψ` divides `D`.
private theorem minusInf_eval_add {D : ℕ} (ys : Fin n → ℤ) (ψ : CooperFormula n)
    (hn : ψ.normalized) (hD : ∀ d ∈ ψ.divisors, d ∣ D) (x c : ℤ) :
    ψ.minusInf.eval ys (x + c * D) ↔ ψ.minusInf.eval ys x := by
  induction ψ with
  | tru => exact Iff.rfl
  | fls => exact Iff.rfl
  | lit l =>
    cases l with
    | le i k ks =>
      simp only [CooperFormula.normalized, CooperLiteral.coeff, Finset.mem_insert,
        Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl <;>
        simp [CooperFormula.minusInf, CooperFormula.eval, CooperLiteral.eval]
    | dvd d i k ks =>
      exact dvd_shift (shift_of_divisors hD c) _ _ _
    | ndvd d i k ks =>
      exact not_congr (dvd_shift (shift_of_divisors hD c) _ _ _)
  | conj φ ψ ihφ ihψ =>
    simp only [CooperFormula.divisors, List.mem_append] at hD
    exact and_congr (ihφ hn.1 fun d hd => hD d (.inl hd)) (ihψ hn.2 fun d hd => hD d (.inr hd))
  | disj φ ψ ihφ ihψ =>
    simp only [CooperFormula.divisors, List.mem_append] at hD
    exact or_congr (ihφ hn.1 fun d hd => hD d (.inl hd)) (ihψ hn.2 fun d hd => hD d (.inr hd))

-- `ψ_{-∞}` agrees with `ψ` at every point left of some bound.
private theorem exists_minusInf_eval_iff (ys : Fin n → ℤ) (ψ : CooperFormula n) :
    ∃ z : ℤ, ∀ x < z, (ψ.minusInf.eval ys x ↔ ψ.eval ys x) := by
  induction ψ with
  | tru => exact ⟨0, fun _ _ => Iff.rfl⟩
  | fls => exact ⟨0, fun _ _ => Iff.rfl⟩
  | lit l =>
    cases l with
    | le i k ks =>
      by_cases h₁ : k = 1
      · subst h₁
        refine ⟨i - ∑ j, ks j * ys j, fun x hx => ?_⟩
        simp only [CooperFormula.minusInf, ↓reduceIte, CooperFormula.eval, CooperLiteral.eval,
          false_iff, not_le]
        omega
      · by_cases h₂ : k = -1
        · subst h₂
          refine ⟨∑ j, ks j * ys j - i + 1, fun x hx => ?_⟩
          simp only [CooperFormula.minusInf, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte,
            CooperFormula.eval, CooperLiteral.eval, true_iff]
          omega
        · exact ⟨0, fun _ _ => by simp [CooperFormula.minusInf, h₁, h₂]⟩
    | dvd d i k ks => exact ⟨0, fun _ _ => Iff.rfl⟩
    | ndvd d i k ks => exact ⟨0, fun _ _ => Iff.rfl⟩
  | conj φ ψ ihφ ihψ =>
    obtain ⟨z₁, h₁⟩ := ihφ
    obtain ⟨z₂, h₂⟩ := ihψ
    exact ⟨min z₁ z₂, fun x hx => and_congr (h₁ x (lt_min_iff.1 hx).1) (h₂ x (lt_min_iff.1 hx).2)⟩
  | disj φ ψ ihφ ihψ =>
    obtain ⟨z₁, h₁⟩ := ihφ
    obtain ⟨z₂, h₂⟩ := ihψ
    exact ⟨min z₁ z₂, fun x hx => or_congr (h₁ x (lt_min_iff.1 hx).1) (h₂ x (lt_min_iff.1 hx).2)⟩

-- If `ψ(x)` holds and `x` lies in no interval `[l, l + D)` with `l` a lower bound of `ψ`, then
-- `ψ(x - D)` holds, when every divisor of `ψ` divides `D`.
private theorem eval_sub {D : ℕ} (ys : Fin n → ℤ) (ψ : CooperFormula n) (hn : ψ.normalized)
    (hD : ∀ d ∈ ψ.divisors, d ∣ D) (x : ℤ)
    (hL : ∀ l ∈ ψ.lowerBoundsList ys, ¬ (l ≤ x ∧ x < l + D)) (hx : ψ.eval ys x) :
    ψ.eval ys (x - D) := by
  induction ψ with
  | tru => trivial
  | fls => exact hx
  | lit l =>
    cases l with
    | le i k ks =>
      simp only [CooperFormula.normalized, CooperLiteral.coeff, Finset.mem_insert,
        Finset.mem_singleton] at hn
      simp only [CooperFormula.eval, CooperLiteral.eval] at hx ⊢
      rcases hn with rfl | rfl | rfl
      · simp only [CooperFormula.lowerBoundsList, ↓reduceIte, List.mem_singleton, forall_eq] at hL
        omega
      · omega
      · simpa using hx
    | dvd d i k ks =>
      rw [sub_eq_add_neg, ← neg_one_mul]
      exact (dvd_shift (shift_of_divisors hD (-1)) _ _ _).2 hx
    | ndvd d i k ks =>
      rw [sub_eq_add_neg, ← neg_one_mul]
      exact (not_congr (dvd_shift (shift_of_divisors hD (-1)) _ _ _)).2 hx
  | conj φ ψ ihφ ihψ =>
    simp only [CooperFormula.divisors, List.mem_append] at hD
    simp only [CooperFormula.lowerBoundsList, List.mem_append] at hL
    exact ⟨ihφ hn.1 (fun d hd => hD d (.inl hd)) (fun l hl => hL l (.inl hl)) hx.1,
      ihψ hn.2 (fun d hd => hD d (.inr hd)) (fun l hl => hL l (.inr hl)) hx.2⟩
  | disj φ ψ ihφ ihψ =>
    simp only [CooperFormula.divisors, List.mem_append] at hD
    simp only [CooperFormula.lowerBoundsList, List.mem_append] at hL
    exact hx.imp (ihφ hn.1 (fun d hd => hD d (.inl hd)) (fun l hl => hL l (.inl hl)))
      (ihψ hn.2 (fun d hd => hD d (.inr hd)) (fun l hl => hL l (.inr hl)))

-- The second statement of Cooper's theorem.
private theorem cooper_lemma (ψ : CooperFormula n) (ys : Fin n → ℤ) (hn : ψ.normalized)
    (hd : ψ.divisorsPos) :
    (∃ x : ℤ, ψ.eval ys x) ↔
      ((∃ j ∈ Finset.range ψ.delta, ψ.minusInf.eval ys ↑j) ∨
        ∃ l ∈ ψ.lowerBounds ys, ∃ j ∈ Finset.range ψ.delta, ψ.eval ys (l + ↑j)) := by
  have hDpos : 0 < ψ.delta := foldl_lcm_pos _ Nat.one_pos (pos_of_mem_divisors ψ hd)
  have hdvd : ∀ d ∈ ψ.divisors, d ∣ ψ.delta := (dvd_foldl_lcm _ 1).2
  obtain ⟨z, hz⟩ := exists_minusInf_eval_iff ys ψ
  -- Every point has a point left of `z` that is congruent to it modulo `δ`.
  have below : ∀ y : ℤ, ∃ N : ℕ, y - N * ψ.delta < z := fun y => by
    refine ⟨(y - z).toNat + 1, ?_⟩
    have h : (((y - z).toNat + 1 : ℕ) : ℤ) ≤ (((y - z).toNat + 1 : ℕ) : ℤ) * ψ.delta := by
      exact_mod_cast Nat.le_mul_of_pos_right _ hDpos
    omega
  constructor
  · rintro ⟨x, hx⟩
    by_cases hb : ∃ l ∈ ψ.lowerBounds ys, ∃ j ∈ Finset.range ψ.delta, ψ.eval ys (l + ↑j)
    · exact .inr hb
    left
    push Not at hb
    -- Without a witness `l + j`, `ψ` holds at `x - N * δ` for every `N`.
    have key : ∀ N : ℕ, ψ.eval ys (x - N * ψ.delta) := by
      intro N
      induction N with
      | zero => simpa using hx
      | succ N ih =>
        have h := eval_sub ys ψ hn hdvd (x - N * ψ.delta) (fun l hl ⟨h₁, h₂⟩ =>
          hb l (List.mem_toFinset.2 hl) (x - N * ψ.delta - l).toNat
            (Finset.mem_range.2 (by omega)) (by rwa [Int.toNat_of_nonneg (by omega),
              add_sub_cancel])) ih
        rwa [show x - N * ψ.delta - ψ.delta = x - ((N + 1 : ℕ) : ℤ) * ψ.delta by push_cast; ring]
          at h
    obtain ⟨N, hN⟩ := below x
    have hM : ψ.minusInf.eval ys (x - N * ψ.delta) := (hz _ hN).2 (key N)
    have hD0 : (ψ.delta : ℤ) ≠ 0 := by exact_mod_cast hDpos.ne'
    have h₀ : 0 ≤ x % ψ.delta := Int.emod_nonneg x hD0
    have h₁ : x % ψ.delta < ψ.delta := Int.emod_lt_of_pos x (by exact_mod_cast hDpos)
    refine ⟨(x % ψ.delta).toNat, Finset.mem_range.2 (by omega), ?_⟩
    rw [Int.toNat_of_nonneg h₀, ← minusInf_eval_add ys ψ hn hdvd _ (x / ψ.delta - N)]
    rwa [show x % ψ.delta + (x / ψ.delta - N) * ψ.delta = x - N * ψ.delta by
      linear_combination Int.emod_add_ediv_mul x ψ.delta]
  · rintro (⟨j, -, hM⟩ | ⟨l, -, j, -, h⟩)
    · obtain ⟨N, hN⟩ := below j
      refine ⟨j - N * ψ.delta, (hz _ hN).1 ?_⟩
      rwa [show (j : ℤ) - N * ψ.delta = j + -(N : ℤ) * ψ.delta by ring,
        minusInf_eval_add ys ψ hn hdvd]
    · exact ⟨_, h⟩

/-- **Cooper's theorem.** Let `φ(x)` be a quantifier-free formula in negation normal
form over the integers whose atoms are linear inequalities
`i ≤ k * x + ∑ j, ks j * ys j` and divisibility literals
`↑d ∣ i + k * x + ∑ j, ks j * ys j` and their negations, with `d > 0`. Let `m` be
the positive least common multiple of the nonzero coefficients of `x` (`m = 1` if
there are none). The normalization of `φ` multiplies every atom in which `x`
occurs by `m / |k|`, scaling the divisor of a divisibility literal too, so that
the coefficient of `x` becomes `±m`; leaves atoms without `x` unchanged; replaces
`m * x` by `x`; and adjoins the conjunct `m ∣ x`. The normalization is normalized
(every coefficient of `x` in `{1, -1, 0}`), has positive divisors, and preserves
existential satisfiability: `∃ x : ℤ, φ(x)` holds if and only if
`∃ x : ℤ, φ.normalize(x)` holds. Moreover, for every normalized formula `ψ` with
positive divisors, letting `δ` be the least common multiple of the divisors of the
divisibility literals in which `x` occurs (`δ = 1` if there are none), `L` the set
of lower bounds `i - ∑ j, ks j * ys j` of the atoms
`i ≤ x + ∑ j, ks j * ys j`, and `ψ_{-∞}(j)` the formula `ψ` with each atom
`i ≤ x + ∑ j, ks j * ys j` replaced by `⊥`, each atom
`i ≤ -x + ∑ j, ks j * ys j` by `⊤`, and `x` replaced by `j` in the remaining atoms,
`∃ x : ℤ, ψ(x)` holds if and only if `ψ_{-∞}(j)` holds for some `j < δ` or
`ψ(l + j)` holds for some lower bound `l ∈ L` and some `j < δ`. Applied to
innermost quantifiers, this is Cooper's quantifier elimination procedure for
Presburger arithmetic. The theorem is due to D. C. Cooper (1972).
Source: T. Nipkow, "Linear quantifier elimination", _Journal of Automated
Reasoning_ 45(2):189–212, 2010, `https://www21.in.tum.de/~nipkow/pubs/jar10.pdf`,
Section 6.1 (atoms of linear integer arithmetic) and Section 6.4 (Cooper's theorem
and its implementation). -/
theorem cooper_theorem {n : ℕ} (φ : CooperFormula n)
    (ys : Fin n → ℤ) (hdiv : φ.divisorsPos) :
    (φ.normalize.normalized ∧ φ.normalize.divisorsPos ∧
      ((∃ x : ℤ, φ.eval ys x) ↔ (∃ x : ℤ, φ.normalize.eval ys x)))
    ∧ ∀ (ψ : CooperFormula n) (ys' : Fin n → ℤ),
        ψ.normalized → ψ.divisorsPos →
        ((∃ x : ℤ, ψ.eval ys' x) ↔
          ((∃ j ∈ Finset.range ψ.delta, ψ.minusInf.eval ys' ↑j) ∨
            ∃ l ∈ ψ.lowerBounds ys', ∃ j ∈ Finset.range ψ.delta,
              ψ.eval ys' (l + ↑j))) :=
  ⟨normalize_spec φ ys hdiv, fun ψ ys' hn hd => cooper_lemma ψ ys' hn hd⟩

end Cslib.Logic.CooperWanted
