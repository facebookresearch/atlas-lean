/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.NegativeBaseDigitSquareCongruence
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbers

/-!
# Every finite set of positive integers is good in an even negative base

We prove Theorem 3.2 of Grundman's *Closing an Open Problem on Negative Base Happy Numbers*: for
an even integer $b \le -4$, every finite set of positive integers is $(2, b)$-good.

Two distinct elements $x$ and $y$ of a finite set can be merged by a composition of the
digit-square map $S_{2,b}$ and the successor map $I$, and whether this is possible only depends on
the difference $x - y$: applying $S_{2,b} \circ I^n$ for a suitable $n$ replaces the difference
$d$ by $S_{2,b}(z + d) - S_{2,b}(z)$, for any integer $z$ we like. A nonzero difference divisible
by $|b| + 1$ is merged in one such step, so it suffices to find, for each difference $d$, an
integer $z$ with $S_{2,b}(z + d) \equiv S_{2,b}(z) \pmod{|b| + 1}$. Taking $z = 0$ replaces $d$
by $S_{2,b}(d)$, which brings a positive difference below a fixed bound.

* For $b \le -12$ we follow the source: Lemma 2.2 brings the difference below $2b^2$ and Lemma
  3.1 provides the required $z$, through the integers $c b^4 + (|b| - 1) b^2 + (|b| - 1) - w$
  of the source.
* For $-10 \le b \le -4$, which the source settles by citing earlier work, a positive difference
  is brought to at most $|b|^3$ (or below $2b^2$ when $b \le -7$) and the required $z$ is read off
  a table of witnesses checked by the kernel.

A single positive integer $t$ forms a good set, since each $u \in U_{2,b}$ has a positive
preimage under $S_{2,b}$, which appending zero digits moves above $t$. Lemma 2.1 of the source
then shows, by induction on the number of elements, that every finite set of positive integers is
good.

Statements from Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The
Fibonacci Quarterly 62 (2024), no. 2, 125–129.
-/

namespace MetaMathlibExt

section Digits

variable {B : ℤ}

private theorem quot_spec (hB : 2 ≤ B) (a : ℤ) :
    -B * (a / -B) + a % -B = a ∧ 0 ≤ a % -B ∧ a % -B < B := by
  refine ⟨Int.mul_ediv_add_emod a (-B), Int.emod_nonneg _ (by omega), ?_⟩
  rw [Int.emod_neg]
  exact Int.emod_lt_of_pos _ (by omega)

private theorem digitSum_decomp (hB : 2 ≤ B) (a : ℤ) :
    negBaseSqDigitSum (-B) a = (a % -B) ^ 2 + negBaseSqDigitSum (-B) (a / -B) := by
  obtain ⟨he, h0, h1⟩ := quot_spec hB a
  conv_lhs => rw [← he]
  exact digitSum_cons hB h0 h1

private theorem digitSum_digit (hB : 2 ≤ B) {d : ℤ} (h0 : 0 ≤ d) (h1 : d < B) :
    negBaseSqDigitSum (-B) d = d ^ 2 := by
  simpa [negBaseSqDigitSum_zero] using digitSum_cons hB (q := 0) h0 h1

-- Nonnegativity and positivity of the digit-square sum, by induction along the digits.
private theorem digitSum_nonneg_and_pos (hB : 2 ≤ B) (a : ℤ) :
    0 ≤ negBaseSqDigitSum (-B) a ∧ (a ≠ 0 → 0 < negBaseSqDigitSum (-B) a) := by
  induction h : digitRank a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases ha : a = 0
    · simp [ha, negBaseSqDigitSum_zero]
    obtain ⟨he, h0, h1⟩ := quot_spec hB a
    have hlt := digitRank_lt hB h0 h1 (by rwa [he])
    rw [he, h] at hlt
    obtain ⟨hq0, hqpos⟩ := ih _ hlt (a / -B) rfl
    rw [digitSum_decomp hB a]
    refine ⟨add_nonneg (sq_nonneg _) hq0, fun _ => ?_⟩
    rcases eq_or_ne (a / -B) 0 with hq | hq
    · have hr : 0 < a % -B := by
        rw [hq, mul_zero, zero_add] at he
        omega
      positivity
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (hqpos hq)

private theorem digitSum_nonneg (hB : 2 ≤ B) (a : ℤ) : 0 ≤ negBaseSqDigitSum (-B) a :=
  (digitSum_nonneg_and_pos hB a).1

private theorem digitSum_pos (hB : 2 ≤ B) {a : ℤ} (ha : a ≠ 0) : 0 < negBaseSqDigitSum (-B) a :=
  (digitSum_nonneg_and_pos hB a).2 ha

-- After `digitRank a` divisions by the base, nothing is left of `a`.
private theorem iterate_div_eq_zero (hB : 2 ≤ B) :
    ∀ (M : ℕ) (a : ℤ), digitRank a ≤ M → (fun a => a / -B)^[M] a = 0 := by
  intro M
  induction M with
  | zero =>
    intro a ha
    have := Int.natAbs_eq_zero (a := a)
    unfold digitRank at ha
    simp only [Function.iterate_zero, id_eq]
    omega
  | succ M ih =>
    intro a ha
    rw [Function.iterate_succ_apply]
    by_cases ha0 : a = 0
    · subst ha0
      rw [Int.zero_ediv]
      exact Function.iterate_fixed (f := fun a => a / -B) (Int.zero_ediv _) M
    obtain ⟨he, h0, h1⟩ := quot_spec hB a
    have hlt := digitRank_lt hB h0 h1 (by rwa [he])
    rw [he] at hlt
    exact ih _ (by omega)

-- Digits placed above the digits of `a` contribute their own digit-square sum.
private theorem digitSum_pow_mul_add (hB : 2 ≤ B) :
    ∀ (M : ℕ) (x a : ℤ), (fun a => a / -B)^[M] a = 0 →
      negBaseSqDigitSum (-B) ((-B) ^ M * x + a) =
        negBaseSqDigitSum (-B) x + negBaseSqDigitSum (-B) a := by
  intro M
  induction M with
  | zero =>
    intro x a ha
    simp only [Function.iterate_zero, id_eq] at ha
    simp [ha, negBaseSqDigitSum_zero]
  | succ M ih =>
    intro x a ha
    rw [Function.iterate_succ_apply] at ha
    obtain ⟨he, h0, h1⟩ := quot_spec hB a
    have hrw : (-B) ^ (M + 1) * x + a = -B * ((-B) ^ M * x + a / -B) + a % -B := by
      rw [pow_succ]
      linear_combination -he
    rw [hrw, digitSum_cons hB h0 h1, ih x _ ha, digitSum_decomp hB a]
    ring

private theorem quot_bounds (hB : 2 ≤ B) {a lo hi : ℤ} (hlo : lo ≤ a) (hhi : a ≤ hi) :
    -B * (a / -B) ≤ hi ∧ lo - (B - 1) ≤ -B * (a / -B) := by
  obtain ⟨he, h0, h1⟩ := quot_spec hB a
  constructor <;> linarith

-- An integer between `-|b|(|b| - 1)` and `(|b| - 1)b^2 + |b| - 1` has at most three digits.
private theorem iterate_three (hB : 2 ≤ B) {a : ℤ} (hlo : -(B * (B - 1)) ≤ a)
    (hhi : a ≤ (B - 1) * B ^ 2 + (B - 1)) : (fun a => a / -B)^[3] a = 0 := by
  change a / -B / -B / -B = 0
  obtain ⟨h₁, h₁'⟩ := quot_bounds hB hlo hhi
  set q₁ := a / -B
  have hq₁ : q₁ ≤ B - 1 := by
    by_contra! h
    nlinarith
  have hq₁' : -(B * (B - 1)) ≤ q₁ := by
    by_contra! h
    nlinarith
  obtain ⟨h₂, h₂'⟩ := quot_bounds hB hq₁' hq₁
  set q₂ := q₁ / -B
  have hq₂ : q₂ ≤ B - 1 := by
    by_contra! h
    nlinarith
  have hq₂' : 0 ≤ q₂ := by
    by_contra! h
    nlinarith
  obtain ⟨h₃, h₃'⟩ := quot_bounds hB hq₂' hq₂
  set q₃ := q₂ / -B
  have : q₃ ≤ 0 := by
    by_contra! h
    nlinarith
  have : 0 ≤ q₃ := by
    by_contra! h
    nlinarith
  omega

end Digits

section Bound

variable {B : ℤ}

private theorem digitSum_le_of_abs_le (hB : 2 ≤ B) :
    ∀ (L : ℕ) (a : ℤ), |a| ≤ B ^ L → negBaseSqDigitSum (-B) a ≤ (B - 1) ^ 2 * ((L : ℤ) + 2) := by
  intro L
  induction L with
  | zero =>
    intro a ha
    rw [pow_zero, abs_le] at ha
    have h1 := digitSum_digit hB (d := 1) (by norm_num) (by omega)
    rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with rfl | rfl | rfl
    · have h := digitSum_cons hB (q := 1) (d := B - 1) (by omega) (by omega)
      rw [show -B * 1 + (B - 1) = -1 by ring, h1] at h
      rw [h]
      nlinarith
    · rw [negBaseSqDigitSum_zero]
      positivity
    · rw [h1]
      nlinarith
  | succ L ih =>
    intro a ha
    obtain ⟨he, h0, h1⟩ := quot_spec hB a
    rw [pow_succ, abs_le] at ha
    set q := a / -B
    have hP : 0 < B ^ L := pow_pos (by omega) L
    have hq : |q| ≤ B ^ L := by
      rw [abs_le]
      constructor
      · by_contra! h
        nlinarith
      · by_contra! h
        nlinarith
    have hr : (a % -B) ^ 2 ≤ (B - 1) ^ 2 := by nlinarith
    rw [digitSum_decomp hB a]
    have := ih q hq
    push_cast
    nlinarith

private theorem cube_bound (hB : 2 ≤ B) :
    ∀ L : ℕ, (B - 1) ^ 2 * ((L : ℤ) + 6) ≤ B ^ (L + 3) := by
  intro L
  induction L with
  | zero =>
    have := pow_nonneg (show (0 : ℤ) ≤ B - 2 by omega) 3
    norm_num
    nlinarith
  | succ L ih =>
    have h1 : ((L + 1 : ℕ) : ℤ) + 6 ≤ B * ((L : ℤ) + 6) := by
      push_cast
      nlinarith
    calc (B - 1) ^ 2 * (((L + 1 : ℕ) : ℤ) + 6) ≤ (B - 1) ^ 2 * (B * ((L : ℤ) + 6)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = B * ((B - 1) ^ 2 * ((L : ℤ) + 6)) := by ring
      _ ≤ B * B ^ (L + 3) := mul_le_mul_of_nonneg_left ih (by omega)
      _ = B ^ (L + 1 + 3) := by ring

private theorem exists_iterate_le_cube_aux (hB : 2 ≤ B) :
    ∀ (L : ℕ) (a : ℤ), 0 < a → a ≤ B ^ (L + 3) →
      ∃ k : ℕ, (negBaseSqDigitSum (-B))^[k] a ≤ B ^ 3 := by
  intro L
  induction L with
  | zero => exact fun a _ ha => ⟨0, by simpa using ha⟩
  | succ L ih =>
    intro a ha hle
    by_cases hle' : a ≤ B ^ (L + 3)
    · exact ih a ha hle'
    have hS : negBaseSqDigitSum (-B) a ≤ B ^ (L + 3) := by
      have h := digitSum_le_of_abs_le hB (L + 1 + 3) a (by rwa [abs_of_pos ha])
      have h' := cube_bound hB L
      push_cast at h
      linarith
    rcases (digitSum_nonneg hB a).eq_or_lt with h0 | h0
    · refine ⟨1, ?_⟩
      rw [Function.iterate_one, ← h0]
      positivity
    · obtain ⟨k, hk⟩ := ih _ h0 hS
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

-- A version of Lemma 2.2 of the source with the weaker bound `|b|^3`, valid for every `b ≤ -2`.
private theorem exists_iterate_le_cube (hB : 2 ≤ B) {a : ℤ} (ha : 0 < a) :
    ∃ k : ℕ, (negBaseSqDigitSum (-B))^[k] a ≤ B ^ 3 := by
  refine exists_iterate_le_cube_aux hB a.toNat a ha ?_
  have h1 : (a.toNat : ℤ) < 2 ^ a.toNat := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℤ) ^ a.toNat ≤ B ^ a.toNat := pow_le_pow_left₀ (by norm_num) hB _
  have h3 : B ^ a.toNat ≤ B ^ (a.toNat + 3) := pow_le_pow_right₀ (by omega) (by omega)
  have h4 : a = (a.toNat : ℤ) := (Int.toNat_of_nonneg ha.le).symm
  omega

end Bound

section Merge

/-- The composition of the maps `S_{2,b}` (for `true`) and `I` (for `false`) listed by `l`, as in
`isNegBaseGood_of_image_comp`. -/
private def comp (b : ℤ) (l : List Bool) : ℤ → ℤ :=
  (l.map fun op => if op then negBaseSqDigitSum b else fun t => t + 1).foldr (· ∘ ·) id

private theorem comp_append (b : ℤ) (l₁ l₂ : List Bool) :
    comp b (l₁ ++ l₂) = comp b l₁ ∘ comp b l₂ := by
  induction l₁ with
  | nil => rfl
  | cons op l ih =>
    simp only [comp, List.cons_append, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    rfl

private theorem comp_replicate (b : ℤ) (n : ℕ) (t : ℤ) :
    comp b (List.replicate n false) t = t + n := by
  induction n with
  | zero => simp [comp]
  | succ n ih =>
    simp only [comp, List.replicate_succ, List.map_cons, List.foldr_cons, Bool.false_eq_true,
      ite_false, Function.comp_apply] at ih ⊢
    rw [ih]
    push_cast
    ring

private theorem comp_step (b : ℤ) (n : ℕ) (t : ℤ) :
    comp b (true :: List.replicate n false) t = negBaseSqDigitSum b (t + n) := by
  rw [← comp_replicate b n t]
  rfl

private theorem comp_pos {B : ℤ} (hB : 2 ≤ B) (l : List Bool) {t : ℤ} (ht : 0 < t) :
    0 < comp (-B) l t := by
  induction l with
  | nil => exact ht
  | cons op l ih =>
    change 0 < (if op then negBaseSqDigitSum (-B) else fun t => t + 1) (comp (-B) l t)
    cases op
    · change 0 < comp (-B) l t + 1
      omega
    · exact digitSum_pos hB ih.ne'

/-- Two integers at difference `d` can be sent to the same integer by one composition of the
maps `S_{2,b}` and `I`. -/
private def Joinable (b d : ℤ) : Prop :=
  ∀ x y : ℤ, x - y = d → ∃ l : List Bool, comp b l x = comp b l y

private theorem joinable_zero (b : ℤ) : Joinable b 0 :=
  fun x y h => ⟨[], by rw [show x = y by omega]⟩

private theorem Joinable.neg {b d : ℤ} (h : Joinable b d) : Joinable b (-d) := by
  intro x y hxy
  obtain ⟨l, hl⟩ := h y x (by omega)
  exact ⟨l, hl.symm⟩

variable {B : ℤ}

-- Adding a large power of the base to both shifted integers turns any shift into a valid `I^n`.
private theorem exists_shift (hB : 2 ≤ B) (x y z : ℤ) :
    ∃ n : ℕ, negBaseSqDigitSum (-B) (x + n) - negBaseSqDigitSum (-B) (y + n) =
      negBaseSqDigitSum (-B) (z + (x - y)) - negBaseSqDigitSum (-B) z := by
  set K := digitRank z + digitRank (z + (x - y)) + (y - z).toNat
  have hpow : (-B) ^ (2 * K) = (B ^ 2) ^ K := by rw [pow_mul, neg_sq]
  have h1 : (K : ℤ) < 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℤ) ^ K ≤ (B ^ 2) ^ K := pow_le_pow_left₀ (by norm_num) (by nlinarith) _
  have h3 : y - z ≤ ((y - z).toNat : ℤ) := Int.self_le_toNat _
  have h4 : ((y - z).toNat : ℤ) ≤ K := by simp only [K]; push_cast; omega
  have hn : 0 ≤ (-B) ^ (2 * K) + z - y := by rw [hpow]; omega
  refine ⟨((-B) ^ (2 * K) + z - y).toNat, ?_⟩
  rw [Int.toNat_of_nonneg hn]
  have e₁ : x + ((-B) ^ (2 * K) + z - y) = (-B) ^ (2 * K) * 1 + (z + (x - y)) := by ring
  have e₂ : y + ((-B) ^ (2 * K) + z - y) = (-B) ^ (2 * K) * 1 + z := by ring
  rw [e₁, e₂, digitSum_pow_mul_add hB _ _ _ (iterate_div_eq_zero hB _ _ (by omega)),
    digitSum_pow_mul_add hB _ _ _ (iterate_div_eq_zero hB _ _ (by omega))]
  ring

private theorem Joinable.of_step (hB : 2 ≤ B) {d : ℤ} (z : ℤ)
    (h : Joinable (-B) (negBaseSqDigitSum (-B) (z + d) - negBaseSqDigitSum (-B) z)) :
    Joinable (-B) d := by
  intro x y hxy
  obtain ⟨n, hn⟩ := exists_shift hB x y z
  rw [hxy] at hn
  obtain ⟨l, hl⟩ := h _ _ hn
  refine ⟨l ++ (true :: List.replicate n false), ?_⟩
  simp only [comp_append, Function.comp_apply, comp_step]
  exact hl

private theorem Joinable.of_iterate (hB : 2 ≤ B) {d : ℤ} (k : ℕ)
    (h : Joinable (-B) ((negBaseSqDigitSum (-B))^[k] d)) : Joinable (-B) d := by
  induction k generalizing d with
  | zero => exact h
  | succ k ih =>
    refine Joinable.of_step hB 0 (ih ?_)
    simpa [negBaseSqDigitSum_zero] using h

-- A difference divisible by `|b| + 1` is joined by one step, as in the source.
private theorem joinable_mul (hB : 2 ≤ B) (k : ℤ) : Joinable (-B) ((B + 1) * k) := by
  refine Joinable.of_step hB (-k) ?_
  rw [show -k + (B + 1) * k = -B * (-k) + 0 by ring, digitSum_cons hB le_rfl (by omega)]
  simpa using joinable_zero (-B)

private theorem Joinable.of_modEq (hB : 2 ≤ B) {d z : ℤ}
    (h : negBaseSqDigitSum (-B) (z + d) ≡ negBaseSqDigitSum (-B) z [ZMOD B + 1]) :
    Joinable (-B) d := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  refine Joinable.of_step hB z ?_
  rw [hk]
  exact joinable_mul hB k

-- If every positive integer has an iterate at most `M`, and every positive difference at most `M`
-- satisfies the congruence, then every difference is joinable.
private theorem joinable_of_bound (hB : 2 ≤ B) (M : ℤ)
    (hit : ∀ a : ℤ, 0 < a → ∃ k : ℕ, (negBaseSqDigitSum (-B))^[k] a ≤ M)
    (hcong : ∀ v : ℤ, 0 < v → v ≤ M → ∃ z : ℤ,
      negBaseSqDigitSum (-B) (z + v) ≡ negBaseSqDigitSum (-B) z [ZMOD B + 1]) (d : ℤ) :
    Joinable (-B) d := by
  have hpos : ∀ a : ℤ, 0 < a → Joinable (-B) a := by
    intro a ha
    obtain ⟨k, hk⟩ := hit a ha
    refine Joinable.of_iterate hB k ?_
    have hnn : 0 ≤ (negBaseSqDigitSum (-B))^[k] a := by
      cases k with
      | zero => exact ha.le
      | succ k =>
        rw [Function.iterate_succ_apply']
        exact digitSum_nonneg hB _
    rcases hnn.eq_or_lt with h0 | h0
    · rw [← h0]
      exact joinable_zero _
    · obtain ⟨z, hz⟩ := hcong _ h0 hk
      exact Joinable.of_modEq hB hz
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · simpa using (hpos (-d) (by omega)).neg
  · exact joinable_zero _
  · exact hpos d hd

end Merge

section Congruence

variable {B : ℤ}

-- The congruence for `b ≤ -12`, from Lemma 3.1 of the source.
private theorem exists_modEq_large (hB : 12 ≤ B) (heven : Even B) {v : ℤ} (hv0 : 0 < v)
    (hv : v < 2 * B ^ 2) : ∃ z : ℤ,
      negBaseSqDigitSum (-B) (z + v) ≡ negBaseSqDigitSum (-B) z [ZMOD B + 1] := by
  have hB2 : 2 ≤ B := by omega
  obtain ⟨w, c, hw0, hwv, hc0, hc, hcong⟩ :=
    exists_negBaseSqDigitSum_congr (-B) (by omega) heven.neg v hv0 (by rwa [neg_sq])
  rw [abs_neg, abs_of_pos (by omega : 0 < B)] at hc hcong
  refine ⟨c * (-B) ^ 4 + (B - 1) * (-B) ^ 2 + (B - 1) - w, ?_⟩
  have e₁ : c * (-B) ^ 4 + (B - 1) * (-B) ^ 2 + (B - 1) - w + v =
      (-B) ^ 3 * (-B * (c + 1) + (B - 1)) + ((B - 1) * -B + v - w - 1) := by ring
  have e₂ : c * (-B) ^ 4 + (B - 1) * (-B) ^ 2 + (B - 1) - w =
      (-B) ^ 3 * (-B * c + 0) + ((B - 1) * (-B) ^ 2 + B - 1 - w) := by ring
  have hB2' : (0 : ℤ) ≤ B ^ 2 := sq_nonneg B
  rw [e₁, e₂, digitSum_pow_mul_add hB2 _ _ _ (iterate_three hB2 (by nlinarith) (by nlinarith)),
    digitSum_pow_mul_add hB2 _ _ _ (iterate_three hB2 (by nlinarith) (by nlinarith)),
    digitSum_cons hB2 (by omega) (by omega), digitSum_cons hB2 le_rfl (by omega),
    digitSum_digit hB2 (by omega) (by omega), digitSum_digit hB2 hc0 (by omega)]
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp hcong)
  apply Int.ModEq.symm
  refine Int.modEq_iff_dvd.mpr ⟨-k + (B - 3), ?_⟩
  linear_combination -hk

-- Turn a table of witnesses into the congruence for every positive difference at most `M`.
private theorem exists_modEq_of_table {M : ℕ} {l : List ℤ}
    (h : ∀ i < M, (negBaseSqDigitSum (-B) (l.getD i 0 + ((i + 1 : ℕ) : ℤ)) -
      negBaseSqDigitSum (-B) (l.getD i 0)) % (B + 1) = 0)
    (v : ℤ) (hv0 : 0 < v) (hv : v ≤ M) : ∃ z : ℤ,
      negBaseSqDigitSum (-B) (z + v) ≡ negBaseSqDigitSum (-B) z [ZMOD B + 1] := by
  have hi := h (v - 1).toNat (by omega)
  rw [show (((v - 1).toNat + 1 : ℕ) : ℤ) = v by omega] at hi
  exact ⟨_, (Int.modEq_iff_dvd.mpr (Int.dvd_of_emod_eq_zero hi)).symm⟩

-- For each `0 < v ≤ 64`, an integer `z` with `S(z + v) ≡ S(z) (mod 5)` in base `-4`.
private def witnesses4 : List ℤ :=
  [-1, -2, 3, 0, -1, -2, 3, 0, -1, -2, 5, -21, 1, 1, 1, -13, -14, 0, 0, -1, -2, 3, 2, 4, -3, -3, 3,
   0, -1, -2, 6, -29, 0, -1, -2, 8, 10, 3, 2, 4, -3, -3, 3, 0, -1, -2, -31, 36, 0, -1, -2, -33, 0,
   -1, -2, -5, 0, -1, 1, 4, -6, 0, 0, 0]

private theorem witnesses4_spec : ∀ i < 64,
    (negBaseSqDigitSum (-4) (witnesses4.getD i 0 + ((i + 1 : ℕ) : ℤ)) -
      negBaseSqDigitSum (-4) (witnesses4.getD i 0)) % (4 + 1) = 0 := by
  decide +kernel

-- For each `0 < v ≤ 216`, an integer `z` with `S(z + v) ≡ S(z) (mod 7)` in base `-6`.
private def witnesses6 : List ℤ :=
  [-3, -14, 2, 4, 3, 12, -1, 3, 0, 0, 2, 72, -5, 0, -3, -1, 0, 6, -4, 0, -3, -1, 0, 36, -1, 3, 0, 0,
   5, -43, 2, 2, -2, -3, 1, 78, -34, 6, -1, 3, 1, -1, -3, -9, -1, 9, -2, -1, 0, 1, 1, -2, -3, -19,
   0, 1, 1, -2, 1, 6, -2, -3, -1, 4, -2, -1, -1, 3, 0, 0, 7, -499, 1, -1, -8, 1, -4, 30, 0, 1, 1,
   -2, -3, -7, 1, -1, -6, 1, -4, 12, 1, -1, -7, 1, -4, -7, 0, 1, 1, -2, 2, -7, -2, 0, -3, -1, 0, 42,
   2, 2, -2, -3, -5, -25, 0, 1, 1, -2, -3, 18, 1, -1, -6, 1, -4, 12, 1, -1, -7, 1, -4, -7, 0, 1, 1,
   -2, 2, -7, -2, 0, -3, -1, 0, 114, 2, 2, -2, -3, 1, 24, -12, -11, -1, -8, -2, -1, 0, 1, 1, -2, -3,
   -13, 0, 1, 1, -2, 1, 6, -2, -3, -1, 4, -2, -1, -1, 3, 0, 0, 47, 78, 1, -1, 3, 1, -4, 42, 2, 2,
   -2, -3, 4, 0, 3, 8, 2, -8, 4, 0, 3, 4, 2, 5, 5, -13, 2, 2, -2, -3, -5, 6, 0, 1, 1, -2, -3, 402]

private theorem witnesses6_spec : ∀ i < 216,
    (negBaseSqDigitSum (-6) (witnesses6.getD i 0 + ((i + 1 : ℕ) : ℤ)) -
      negBaseSqDigitSum (-6) (witnesses6.getD i 0)) % (6 + 1) = 0 := by
  decide +kernel

-- For each `0 < v ≤ 127`, an integer `z` with `S(z + v) ≡ S(z) (mod 9)` in base `-8`.
private def witnesses8 : List ℤ :=
  [-4, 30, 0, 6, 2, 0, 3, 24, -1, 0, -14, -1, 13, -6, 0, -249, -6, 1, -1, -6, 1, 3, -3, -1, 0, 13,
   -3, -4, -6, -3, -4, 56, 0, -4, -3, -4, 11, -3, 1, 8, -3, 1, -1, 6, 1, 8, -3, -1, -1, 0, -5, -1,
   -6, -6, 0, -73, 3, 3, -14, 0, 0, 12, 1, 200, -62, 1, -1, 9, 1, 3, -3, -1, 0, -12, -3, -4, -6, 2,
   -4, 32, 2, -1, 10, 2, -3, -4, -6, 24, 3, -3, -4, 0, 0, 6, 6, -9, 3, 3, -11, 0, 0, 2, -7, 96, 2,
   -1, 6, 2, -3, 3, -6, 8, 0, -3, -3, -4, -10, -3, 3, -9, -1, 0, -13, -1, -14, 2, 0]

private theorem witnesses8_spec : ∀ i < 127,
    (negBaseSqDigitSum (-8) (witnesses8.getD i 0 + ((i + 1 : ℕ) : ℤ)) -
      negBaseSqDigitSum (-8) (witnesses8.getD i 0)) % (8 + 1) = 0 := by
  decide +kernel

-- For each `0 < v ≤ 199`, an integer `z` with `S(z + v) ≡ S(z) (mod 11)` in base `-10`.
private def witnesses10 : List ℤ :=
  [-5, 38, 4, 8, -1, -4, 2, -1, 3, 40, -1, 6, -4, -3, -8, -2, 5, -8, -2, -391, 0, -2, 6, 5, 2, -11,
   -7, -4, -5, 30, 2, 3, -3, 0, -9, 2, 0, 2, -7, -111, -2, -1, -5, 3, -5, -7, 4, 2, -8, 20, 3, -1,
   -11, 3, -5, 14, 8, 8, -8, -11, 2, 3, -3, 0, 9, 2, 0, -5, -7, 10, 0, -2, -5, 5, 2, 4, 6, -4, 3,
   -61, -1, -5, 5, -3, 6, -2, -6, 7, -2, -111, 4, 4, 0, -7, -3, -1, -1, 0, 1, 410, -98, -3, -1, 2,
   -2, -23, -3, 3, -4, -1, 1, -15, -6, 17, 0, 0, -8, 1, -6, -31, -3, 4, 0, -6, -3, -1, -1, 0, 5,
   -81, 6, -3, -2, 1, 1, 7, -17, -7, 4, -81, 7, 0, 1, -1, -10, 1, -2, -2, 0, 50, 7, 0, 1, -1, -15,
   1, -2, -2, 0, -21, 6, 5, -2, 1, 1, 5, -10, -7, 7, -101, 4, 4, 0, -12, -3, -1, -1, 0, -9, 10, 1,
   -3, 7, -8, 0, 0, 6, 1, 3, -21, -1, 6, 5, -3, 12, -2, 4, 2, -2]

private theorem witnesses10_spec : ∀ i < 199,
    (negBaseSqDigitSum (-10) (witnesses10.getD i 0 + ((i + 1 : ℕ) : ℤ)) -
      negBaseSqDigitSum (-10) (witnesses10.getD i 0)) % (10 + 1) = 0 := by
  decide +kernel

end Congruence

-- Every difference can be joined in an even base `b ≤ -4`.
private theorem joinable_of_even {B : ℤ} (hB : 4 ≤ B) (heven : Even B) (d : ℤ) :
    Joinable (-B) d := by
  have hB2 : 2 ≤ B := by omega
  -- Lemma 2.2 of the source, for `b ≤ -7`.
  have hit₇ (h : 7 ≤ B) (a : ℤ) (ha : 0 < a) :
      ∃ k : ℕ, (negBaseSqDigitSum (-B))^[k] a ≤ 2 * B ^ 2 - 1 := by
    obtain ⟨k, -, hk⟩ := exists_iterate_negBaseSqDigitSum_lt (-B) (by omega) {a} (by simpa)
    refine ⟨k, ?_⟩
    have := hk a (Finset.mem_singleton_self a)
    rw [neg_sq] at this
    omega
  obtain ⟨t, rfl⟩ := heven
  by_cases h12 : 12 ≤ t + t
  · exact joinable_of_bound hB2 _ (hit₇ (by omega)) (fun v hv0 hv =>
      exists_modEq_large h12 ⟨t, rfl⟩ hv0 (by omega)) d
  rcases (show t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl
  · exact joinable_of_bound hB2 _ (fun a ha => exists_iterate_le_cube hB2 ha)
      (fun v hv0 hv => exists_modEq_of_table witnesses4_spec v hv0 (by norm_num at hv ⊢; omega)) d
  · exact joinable_of_bound hB2 _ (fun a ha => exists_iterate_le_cube hB2 ha)
      (fun v hv0 hv => exists_modEq_of_table witnesses6_spec v hv0 (by norm_num at hv ⊢; omega)) d
  · exact joinable_of_bound hB2 _ (hit₇ (by norm_num))
      (fun v hv0 hv => exists_modEq_of_table witnesses8_spec v hv0 (by norm_num at hv ⊢; omega)) d
  · exact joinable_of_bound hB2 _ (hit₇ (by norm_num))
      (fun v hv0 hv => exists_modEq_of_table witnesses10_spec v hv0 (by norm_num at hv ⊢; omega)) d

/-- **Even bases at most $-4$ make every finite set of positive integers good.** Let $b \le -4$
be an even integer. Then every finite set of positive integers is $(2, b)$-good.

Source: Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), Article 62-2/grundman11162023, Theorem 3.2. -/
public theorem isNegBaseGood_of_even (b : ℤ) (hb : b ≤ -4) (heven : Even b) (T : Finset ℤ)
    (hT : ∀ t ∈ T, 0 < t) :
    IsNegBaseGood b T := by
  obtain ⟨B, rfl⟩ : ∃ B, b = -B := ⟨-b, by ring⟩
  have hB : 4 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have hevenB : Even B := by simpa using heven
  induction h : T.card using Nat.strong_induction_on generalizing T with
  | ind N ih =>
    rcases Nat.lt_or_ge 1 T.card with hcard | hcard
    · -- Merge two elements and apply Lemma 2.1 of the source.
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
      obtain ⟨l, hl⟩ := joinable_of_even hB hevenB (x - y) x y rfl
      refine isNegBaseGood_of_image_comp (-B) (by omega) T hT l ?_
      refine ih _ ?_ (T.image (comp (-B) l)) ?_ rfl
      · rw [← h]
        refine lt_of_le_of_ne Finset.card_image_le fun he => hxy ?_
        exact Finset.card_image_iff.mp he hx hy hl
      · intro s hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        exact comp_pos hB2 l (hT t ht)
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨t, hsub⟩
    intro u hu
    obtain ⟨hu0, m, hm, hmu⟩ := hu
    -- A preimage of `u`, shifted above `t` by appending zero digits.
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply'] at hmu
    have hp0 : 0 < (negBaseSqDigitSum (-B))^[m] u := by
      rcases m with _ | m
      · simpa using hu0
      · rw [Function.iterate_succ_apply'] at hmu ⊢
        refine digitSum_pos hB2 fun h0 => ?_
        rw [h0, negBaseSqDigitSum_zero, negBaseSqDigitSum_zero] at hmu
        omega
    generalize (negBaseSqDigitSum (-B))^[m] u = p at hmu hp0
    set K := t.toNat
    have hpow : (-B) ^ (2 * K) = (B ^ 2) ^ K := by rw [pow_mul, neg_sq]
    have h1 : (K : ℤ) < 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℤ) ^ K ≤ (B ^ 2) ^ K := pow_le_pow_left₀ (by norm_num) (by nlinarith) _
    have h3 : t ≤ (K : ℤ) := Int.self_le_toNat t
    have h4 : (-B) ^ (2 * K) ≤ (-B) ^ (2 * K) * p := le_mul_of_one_le_right (by omega) hp0
    refine ⟨(-B) ^ (2 * K) * p - t, by omega, 1, one_pos, fun s hs => ?_⟩
    rw [Finset.mem_singleton.mp (hsub hs), Function.iterate_one,
      show t + ((-B) ^ (2 * K) * p - t) = (-B) ^ (2 * K) * p + 0 by ring,
      digitSum_pow_mul_add hB2 _ _ _ (Function.iterate_fixed (f := fun a => a / -B)
        (Int.zero_ediv _) _), negBaseSqDigitSum_zero, add_zero, hmu]

end MetaMathlibExt
