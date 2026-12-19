/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Local atom bounds for exact pairwise independence

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5, p. 75. The exercise asks for cardinal lower bounds on uniform families and
their random-bit consequence. The weighted atom bound and its equality conditions are
established here. The attaining family is the classical orthogonal array OA$(q^2,q+1,q,2)$
over a finite field, written as lines with a slope coordinate; see
A. B. Owen, *Orthogonal Arrays for: Computer Experiments, Visualization, and Integration in
high dimensions* (StatLib notes), section "GF Arrays" (not read; unverified).
-/

open Finset

namespace InformationTheory.PairwiseSeedAtoms

variable {S I A : Type*} [Fintype S] [Fintype I] [Fintype A] [DecidableEq A]

local notation "Q" => (Fintype.card A : ℝ)
local notation "N" => (Fintype.card I : ℝ)
local notation "B" => (1 + Fintype.card I * (Fintype.card A - 1) : ℕ)

/-- **Uniform one- and two-coordinate laws.** The seed weights $p$ are nonnegative and sum
to one. For every coordinate the mass of each letter is $1/M$, and on distinct coordinates
each ordered letter pair has mass $1/M^2$, where $M$ is the alphabet size. The unary law is
required explicitly, even if there are fewer than two coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, uses uniform sampling from a family (multiset). Here the
distribution of the seed labels is allowed to be nonuniform. -/
public structure PairLaw (p : S → ℝ) (H : S → I → A) : Prop where
  nonneg : ∀ s, 0 ≤ p s
  total : ∑ s, p s = 1
  marginal : ∀ i a, Q * (∑ s, if H s i = a then p s else 0) = 1
  pair : ∀ i j, i ≠ j → ∀ a b, Q ^ 2 * (∑ s, if H s i = a ∧ H s j = b then p s else 0) = 1

/-- **Agreement count of two rows.** Count input coordinates on which two functions into the
same finite alphabet take exactly the same value, without weighting the coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(3), p. 75, asks about family size. This statistic is used here to identify the
equality case. -/
public def agreements (u v : I → A) : ℕ := (univ.filter fun i ↦ u i = v i).card

variable {p : S → ℝ} {H : S → I → A} [Nonempty A]

omit [DecidableEq A] in
private theorem budget_cast : (B : ℝ) = 1 + N * (Q - 1) := by
  simp [Nat.cast_sub (Nat.succ_le_of_lt (Fintype.card_pos (α := A)))]

/-- **A shifted agreement score has a fixed second moment.** For every reference word $u$
(not necessarily a row of $H$), let $h_s$ count its agreements with row $s$. Under the
weighted pair law, the score $1+M h_s-N$ has raw second moment $1+N(M-1)$, where $N$ is
the number of coordinates and $M≥1$ the alphabet size. The latter subtraction is natural.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(3), p. 75, hints at orthogonal contrasts. The weighted second-moment identity
for an arbitrary fixed reference row is derived here. -/
public theorem second_moment (h : PairLaw p H) (u : I → A) :
    ∑ s, p s * (1 + Q * agreements (H s) u - N) ^ 2 = (B : ℝ) := by
  classical
  let z (s : S) (i : I) : ℝ := if H s i = u i then 1 else 0
  let a (s : S) := (agreements (H s) u : ℝ)
  have ha (s) : a s = ∑ i, z s i := by
    simp only [a, agreements, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, z]
  have first : Q * (∑ s, p s * a s) = N := by
    simp_rw [ha, mul_sum]; rw [sum_comm]
    have hm (i : I) : (∑ s, Q * (p s * z s i)) = 1 := by
      simpa [z, mul_ite, mul_sum] using h.marginal i (u i)
    simp [hm]
  have second : Q ^ 2 * (∑ s, p s * (a s) ^ 2) = N * (Q + N - 1) := by
    have hij (i j : I) : (∑ s, Q ^ 2 * (p s * (z s i * z s j))) =
        (if i = j then Q - 1 else 0) + 1 := by
      by_cases e : i = j
      · subst j
        have hm := congrArg (Q * ·) (h.marginal i (u i))
        have hid (s) : z s i * z s i = z s i := by dsimp [z]; split_ifs <;> norm_num
        simpa [hid, z, mul_ite, sq, mul_sum, mul_assoc] using hm
      · have hm := h.pair j i (Ne.symm e) (u j) (u i)
        simpa [z, e, ite_and, ite_mul, mul_ite, mul_sum] using hm
    simp_rw [ha, sq (∑ _, _), sum_mul, mul_sum]
    rw [sum_comm]; apply Eq.trans (sum_congr rfl fun i _ ↦ sum_comm)
    simp_rw [hij, sum_add_distrib]; simp; ring
  change ∑ s, p s * (1 + Q * a s - N) ^ 2 = _
  calc _ = (1 - N) ^ 2 * (∑ s, p s) + (2 * (1 - N) * Q) * (∑ s, p s * a s) +
        Q ^ 2 * (∑ s, p s * (a s) ^ 2) := by
          simp only [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro s _; ring
       _ = _ := by rw [budget_cast, h.total, second]; linear_combination (2 * (1 - N)) * first

omit [Fintype S] in
private theorem self_score (s : S) : 1 + Q * agreements (H s) (H s) - N = (B : ℝ) := by
  rw [budget_cast]; simp [agreements]; ring

omit [DecidableEq A] [Nonempty A] in
private theorem bound_pos : (0 : ℝ) < B := by positivity

/-- **No seed atom is heavier than the reciprocal family-size bound.** Even for nonuniform
seed weights, each atom has probability at most $1/(1+N(M-1))$, and if two distinct input
coordinates are available, at most $1/M^2$. Here $M≥1$; for $N=0$ the first bound is one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(1)–(3), p. 75, asks for size lower bounds under uniform sampling. Here the
estimates bound each individual probability, not just its average. -/
public theorem atom_bound (h : PairLaw p H) (s : S) :
    p s ≤ 1 / (B : ℝ) ∧ (2 ≤ Fintype.card I → p s ≤ 1 / Q ^ 2) := by
  constructor
  · have hn t := mul_nonneg (h.nonneg t) (sq_nonneg (1 + Q * agreements (H t) (H s) - N))
    have he := (single_le_sum (fun t _ ↦ hn t) (mem_univ s)).trans_eq (second_moment h (H s))
    rw [self_score] at he
    have hb := bound_pos (I := I) (A := A)
    rw [le_div_iff₀ hb]; apply le_of_mul_le_mul_right (a := (B : ℝ)) _ hb
    simpa [sq, mul_assoc] using he
  · intro hi
    have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hi
    obtain ⟨i, j, hij⟩ := exists_pair_ne I
    let z (t : S) := if H t i = H s i ∧ H t j = H s j then p t else 0
    have hz (t) : 0 ≤ z t := by dsimp [z]; split_ifs <;> simp [h.nonneg]
    have he := single_le_sum (fun t _ ↦ hz t) (mem_univ s)
    have hab := h.pair i j hij (H s i) (H s j)
    change Q ^ 2 * (∑ t, z t) = 1 at hab
    rw [le_div_iff₀ (by positivity), mul_comm, ← hab]
    gcongr; simpa [z] using he

omit [Fintype I] [Nonempty A] in
private theorem sum_support (h : PairLaw p H) : ∑ s with 0 < p s, p s = 1 :=
  (sum_filter_of_ne (fun s _ hs ↦ lt_of_le_of_ne (h.nonneg s) (Ne.symm hs))).trans h.total

omit [Fintype I] [Nonempty A] in
private theorem count_of_cap (h : PairLaw p H) (L : ℕ) (hL : 0 < L) (hc : ∀ s, p s ≤ 1 / L) :
    L ≤ (univ.filter fun s ↦ 0 < p s).card := by
  have Hsum := sum_le_sum (s := univ.filter fun s ↦ 0 < p s) (fun s _ ↦ hc s)
  rw [sum_support h, sum_const, nsmul_eq_mul, mul_one_div] at Hsum
  have H' := (le_div_iff₀ (by exact_mod_cast hL)).mp Hsum
  rw [one_mul] at H'; exact_mod_cast H'

/-- **Cardinality bounds for the positive seed support.** With $N$ coordinates and $M≥1$
letters, at least $1+N(M-1)$ seeds have positive probability. If $N≥2$, there are also at
least $M^2$. Neither an equiprobable seed law nor an injective encoding of functions is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(1)–(3), p. 75, asks for these numerical bounds for a uniform family. Here the
same bounds follow for arbitrary positive seed supports. -/
public theorem support_bounds (h : PairLaw p H) :
    let T := univ.filter fun s ↦ 0 < p s
    B ≤ T.card ∧ (2 ≤ Fintype.card I → Fintype.card A ^ 2 ≤ T.card) := by
  refine ⟨count_of_cap h _ (by positivity) (fun s ↦ (atom_bound h s).1), fun hi ↦ ?_⟩
  exact count_of_cap h _ (by positivity) fun s ↦ by simpa using (atom_bound h s).2 hi

/-- **Saturation fixes every mass and every pairwise row distance.**
For finitely many seeds on $N$ coordinates over $M\ge1$ letters, if the number of positive seeds
equals $B=1+N(M-1)$, they all have mass $1/B$. Any two different positive seeds have rows
agreeing in exactly $(N-1)/M$ places, stated integrally as $1+M h=N$. For singleton support the
second conclusion is vacuous; it does not constrain zero-mass rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(3), p. 75, asks for a lower bound, not a classification at equality. The equal
weights and agreement equation are proved here. -/
public theorem saturated (h : PairLaw p H) (tight : (univ.filter fun s ↦ 0 < p s).card = B) :
    (∀ s, 0 < p s → p s = 1 / (B : ℝ)) ∧ ∀ s t, 0 < p s → 0 < p t → s ≠ t →
      1 + Fintype.card A * agreements (H t) (H s) = Fintype.card I := by
  classical
  have hb := bound_pos (I := I) (A := A)
  have hu (s) (hs : 0 < p s) : p s = 1 / (B : ℝ) := by
    apply (sum_eq_sum_iff_of_le (s := univ.filter fun s ↦ 0 < p s)
      (fun i _ ↦ (atom_bound h i).1)).mp _ s (mem_filter.mpr ⟨mem_univ _, hs⟩)
    rw [sum_support h, sum_const, nsmul_eq_mul, tight]; field_simp
  refine ⟨hu, ?_⟩; intro s t hs ht hst
  let z (t : S) := 1 + Q * agreements (H t) (H s) - N
  have he := sum_erase_add univ (fun t ↦ p t * z t ^ 2) (mem_univ s)
  have hsum : ∑ t, p t * z t ^ 2 = B := second_moment h (H s)
  have hself : p s * z s ^ 2 = B := by rw [hu s hs, show z s = B from self_score s]; field_simp
  rw [hsum, hself] at he
  have hz := (sum_eq_zero_iff_of_nonneg (fun t _ ↦ mul_nonneg (h.nonneg t) (sq_nonneg (z t)))).mp
    (show ∑ t ∈ univ.erase s, p t * z t ^ 2 = 0 by linarith) t
    (mem_erase.mpr ⟨Ne.symm hst, mem_univ _⟩)
  have ht0 := (mul_eq_zero.mp hz).resolve_left ht.ne'
  have htz : z t = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ht0
  exact_mod_cast sub_eq_zero.mp htz

/-- **Total weight of the seeds whose row is a given function.** For real seed weights $p$ and a
seed table $H$, the value at a function $u$ is the sum of $p(s)$ over the seeds $s$ with
$H(s)=u$. When $p$ is a probability vector (for instance under `PairLaw`, see `induced`), this
is the induced law on functions, which merges duplicate rows and drops zero-weight labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5, p. 75, asks for family size. Here all occurrences of one function in a
weighted family are combined before its probability is bounded. -/
public noncomputable def rowMass (p : S → ℝ) (H : S → I → A) (u : I → A) : ℝ := by
  classical exact ∑ s with H s = u, p s

/-- **Balanced ordered pairs in a tight support.**
For finitely many seeds on $N$ coordinates over $M\ge1$ letters, if the number of positive seeds
is $B=1+N(M-1)$, then in any two distinct columns every ordered symbol pair occurs on exactly
$B/M^2$ positive rows. The integer identity below entails divisibility; zero weights are
excluded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5(1),(3), p. 75, asks for two lower bounds. Here saturation and the joint law
yield an exact orthogonal-array index. -/
public theorem saturated_pairs (h : PairLaw p H) (tight : (univ.filter fun s ↦ 0 < p s).card = B)
    (i j : I) (hne : i ≠ j) (a b : A) : Fintype.card A ^ 2 *
      (univ.filter fun s ↦ 0 < p s ∧ H s i = a ∧ H s j = b).card = B := by
  classical
  let T := univ.filter fun s ↦ 0 < p s ∧ H s i = a ∧ H s j = b
  have term (s) : (if H s i = a ∧ H s j = b then p s else 0) =
      if s ∈ T then 1 / (B : ℝ) else 0 := by
    by_cases hs : 0 < p s
    · simp only [T, mem_filter, mem_univ, true_and, hs]; rw [(saturated h tight).1 s hs]
    · have hp := le_antisymm (le_of_not_gt hs) (h.nonneg s); simp [T, hp]
  have hh := h.pair i j hne a b
  simp_rw [term] at hh
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div, ← mul_div_assoc,
    div_eq_iff (bound_pos (I := I) (A := A)).ne', one_mul] at hh
  exact_mod_cast hh

variable [DecidableEq I]

omit [Nonempty A] in
private theorem push_sum (g : (I → A) → ℝ) : ∑ u, rowMass p H u * g u = ∑ s, p s * g (H s) := by
  classical
  simp only [rowMass, sum_filter, sum_mul, ite_mul, zero_mul]; rw [sum_comm]; simp

omit [Nonempty A] in
/-- **The induced distribution on distinct functions remains pairwise uniform.** Consequently
both support and atom bounds apply after duplicate rows of the seed table have been identified.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.5, p. 75, asks about family cardinality. Here the weighted joint laws are
preserved by passing to the induced function distribution. -/
public theorem induced (h : PairLaw p H) : PairLaw (rowMass p H) id := by
  classical
  constructor
  · intro u; exact sum_nonneg fun s _ ↦ h.nonneg s
  · simpa using (push_sum (p := p) (H := H) (fun _ ↦ 1)).trans (by simpa using h.total)
  · intro i a
    have hh := push_sum (p := p) (H := H) (fun u ↦ if u i = a then 1 else 0)
    simpa [mul_ite] using (congrArg (Q * ·) hh).trans (by simpa [mul_ite] using h.marginal i a)
  · intro i j hij a b
    have hh := push_sum (p := p) (H := H) (fun u ↦ if u i = a ∧ u j = b then 1 else 0)
    simpa [mul_ite] using (congrArg (Q ^ 2 * ·) hh).trans
      (by simpa [mul_ite] using h.pair i j hij a b)

/-- **Sharp family from lines with a slope coordinate.** Over a field $F$ of order $q$,
choose a uniform seed $(c,d)∈F^2$. Its row at $x∈F$ is $cx+d$; at an extra coordinate it
is $c$. The $q+1$ columns are pairwise uniform and the $q^2$ positive seeds meet the
$1+N(M-1)$ bound exactly. The construction works in every characteristic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65, give the related affine family on field
inputs. With the extra slope column, the family is the classical orthogonal array
OA$(q^2,q+1,q,2)$ over a finite field:
A. B. Owen, *Orthogonal Arrays for: Computer Experiments, Visualization, and Integration in
high dimensions* (StatLib notes), section "GF Arrays" (not read; unverified). -/
public theorem affine_saturation (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    let H (s : F × F) : Option F → F := fun i ↦ i.elim s.1 (fun x ↦ s.1 * x + s.2)
    let q := Fintype.card F
    PairLaw (fun _ : F × F ↦ 1 / (q : ℝ) ^ 2) H ∧
      Fintype.card (F × F) = 1 + Fintype.card (Option F) * (q - 1) := by
  intro H q
  have hq : 0 < (q : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : 0 < q := Fintype.card_pos
  let w := 1 / (q : ℝ) ^ 2
  have hw : (q : ℝ) ^ 2 * w = 1 := by dsimp [w]; field_simp
  constructor
  · constructor
    · intro _; positivity
    · simpa [Fintype.card_prod, q, w, sq, nsmul_eq_mul] using hw
    · intro i y
      change (q : ℝ) * (∑ s : F × F, if H s i = y then w else 0) = 1
      rw [Fintype.sum_prod_type]; cases i with
      | none =>
        rw [sum_comm]
        change (q : ℝ) * (∑ _ : F, ∑ c : F, if c = y then w else 0) = 1
        have hy : (∑ c : F, if c = y then w else 0) = w := by
          rw [sum_ite_eq' univ y (fun _ ↦ w)]; simp
        simpa [hy, q, sq, mul_assoc] using hw
      | some i =>
        have hl (c : F) : ∑ d : F, (if H (c, d) (some i) = y then w else 0) = w := by
          have he (d : F) : H (c, d) (some i) = y ↔ d = y - c * i := by
            dsimp [H]; constructor <;> intro h <;> linear_combination h
          simp [he]
        simp_rw [hl]; simpa [q, nsmul_eq_mul, sq, mul_assoc] using hw
    · intro i j hij y z
      have unique : ∃! s : F × F, H s i = y ∧ H s j = z := by
        cases i with
        | none =>
          cases j with
          | none => exact (hij rfl).elim
          | some j =>
            refine ⟨(y, z - y * j), ⟨rfl, by simp [H]⟩, ?_⟩
            rintro ⟨a, b⟩ ⟨rfl : a = y, h : a * j + b = z⟩; congr 1; linear_combination h
        | some i =>
          cases j with
          | none =>
            refine ⟨(z, y - z * i), ⟨by simp [H], rfl⟩, ?_⟩
            rintro ⟨a, b⟩ ⟨h : a * i + b = y, rfl : a = z⟩; congr 1; linear_combination h
          | some j =>
            have hn : i - j ≠ 0 := sub_ne_zero.mpr fun e ↦ hij (e ▸ rfl)
            let c := (y - z) / (i - j)
            have he : c * (i - j) = y - z := div_mul_cancel₀ _ hn
            refine ⟨(c, y - c * i), ⟨by simp [H], by dsimp [H]; linear_combination -he⟩, ?_⟩
            rintro ⟨a, b⟩ ⟨h1 : a * i + b = y, h2 : a * j + b = z⟩
            have ha : a = c := (eq_div_iff_mul_eq hn).mpr (by linear_combination h1 - h2)
            exact Prod.ext ha (by dsimp; rw [← ha]; linear_combination h1)
      obtain ⟨s, hs, hu⟩ := unique
      have eqs (t) : (H t i = y ∧ H t j = z) ↔ t = s := ⟨hu t, fun e ↦ e ▸ hs⟩
      simp [eqs, q]
  · simp only [Fintype.card_prod, Fintype.card_option, ← show Fintype.card F = q from rfl]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    change q * q = 1 + (q + 1) * (q - 1); rw [hk]; simp; ring

end InformationTheory.PairwiseSeedAtoms
