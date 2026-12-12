/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Simultaneous discrepancy signing by conditional exponential moments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Algorithms 3.16–3.17, pp. 60–61; Theorem 2.21, p. 22. Vadhan uses conditional expectations
for a MaxCut algorithm and states a concentration bound for independent bounded samples. The
deterministic matrix signing, its potential and finite row thresholds are proved here.
-/

@[expose] public section
open Finset Real
open scoped BigOperators

namespace ConditionalDiscrepancySigning

variable {I : Type*} [Fintype I]

/-- **Signed matrix sums.** Store the real matrix as a list `A` of columns with row set `I`.
Starting at row offsets `y`, add the next column for a true bit and subtract it for false.
Every sign applies to the entire column, not separately to its rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, pp. 60–61. This signed matrix objective is specified here, not the MaxCut objective in
the book. -/
def finish : (A : List (I → ℝ)) → (I → ℝ) → (Fin A.length → Bool) → I → ℝ
  | [], y, _ => y
  | c :: cs, y, r => finish cs (if r 0 then y + c else y - c) (Fin.tail r)

/-- **Remaining row moment factor.** For an unassigned column list `A`, multiply the coshes
of its coefficients in row `i` at the chosen tilt `t`. Each factor accounts for one fair sign.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22, is a concentration inequality. This exact finite sign product is
used for the conditional estimator here. -/
noncomputable def residual (A : List (I → ℝ)) (i : I) (t : ℝ) : ℝ :=
  (A.map fun c => cosh (t * c i)).prod

/-- **Weighted conditional potential.** Given current sums `y`, unassigned columns `A`, row
weights `h` and tilts `t`, sum the current row cosh multiplied by the remaining moment product
and the row weight. Positivity of weights is needed only when extracting individual bounds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Eq. (3.2), p. 61, uses a conditional cut expectation. The weighted matrix potential and
its evaluation formula are developed here. -/
noncomputable def potential (h t : I → ℝ) (A : List (I → ℝ)) (y : I → ℝ) : ℝ :=
  ∑ i, h i * cosh (t i * y i) * residual A i (t i)

private theorem fork (h t y c : I → ℝ) (cs : List (I → ℝ)) :
    (potential h t cs (y + c) + potential h t cs (y - c)) / 2 = potential h t (c :: cs) y := by
  simp only [potential, ← sum_add_distrib, sum_div, residual, List.map_cons, List.prod_cons,
    Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, cosh_add, cosh_sub]
  exact sum_congr rfl fun i _ => by ring

private theorem fair_head {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    (𝔼 r, f r) = ((𝔼 s : Fin n → Bool, f (Fin.cons true s)) + 𝔼 s, f (Fin.cons false s)) / 2 := by
  let e := Fin.consEquiv fun _ : Fin (n + 1) => Bool
  rw [← Fintype.expect_equiv e (fun p => f (e p)) f (fun _ => rfl), ← univ_product_univ,
    expect_product]
  change (𝔼 b : Bool, 𝔼 s : Fin n → Bool, f (Fin.cons b s)) = _
  rw [expect]; simp only [Fintype.sum_bool, card_univ, Fintype.card_bool, NNRat.smul_def]
  norm_num; ring

/-- **Exact conditional expectation.** For any already accumulated offsets and remaining
columns, the displayed potential is the uniform mean final weighted cosh score over the
remaining sign words, using the same fair signs across all rows. It need not assume independent
row discrepancies.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, pp. 60–61, motivates comparing conditional expectations. This exact identity is for
matrix signing and is proved here. -/
theorem conditional (h t : I → ℝ) (A : List (I → ℝ)) (y : I → ℝ) :
    (𝔼 r, ∑ i, h i * cosh (t i * finish A y r i)) = potential h t A y := by
  induction A generalizing y with
  | nil => simp [finish, potential, residual]
  | cons c cs ih =>
    refine (fair_head (n := cs.length)
      (fun r => ∑ i, h i * cosh (t i * finish (c :: cs) y r i))).trans ?_
    simp only [finish, Fin.cons_zero, Fin.tail_cons, ite_true, Bool.false_eq_true, ite_false, ih]
    exact fork h t y c cs

/-- **Deterministic column signing.** Compare the two exact residual potentials, take `+` on
a tie, update all row sums together and recurse. The result is a complete Boolean sign vector.
This choice uses an exact real-order oracle, without sampling any random signs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Algorithm 3.17, p. 61, chooses one vertex color to improve a cut potential. This is its
matrix-signing analogue for a different estimator. -/
noncomputable def sign (h t : I → ℝ) : (A : List (I → ℝ)) → (I → ℝ) → Fin A.length → Bool
  | [], _ => Fin.elim0
  | c :: cs, y =>
    let b := decide (potential h t cs (y + c) ≤ potential h t cs (y - c))
    Fin.cons b (sign h t cs (if b then y + c else y - c))

/-- **Conditional scoring certificate.** For any weights, tilts, offsets and columns, the
returned signs give final weighted cosh score at most the initial conditional potential. At
each recursive call the worse branch may be discarded because the parent is their mean.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, pp. 60–61, derandomizes a MaxCut score. This quantitative certificate follows the matrix
algorithm defined here. -/
theorem sign_spec (h t : I → ℝ) (A : List (I → ℝ)) (y : I → ℝ) :
    (∑ i, h i * cosh (t i * finish A y (sign h t A y) i)) ≤ potential h t A y := by
  induction A generalizing y with
  | nil => simp [finish, potential, residual]
  | cons c cs ih =>
    have e := fork h t y c cs
    by_cases hp : potential h t cs (y + c) ≤ potential h t cs (y - c)
    · simpa [finish, sign, hp] using (ih (y + c)).trans
        (by linarith : potential h t cs (y + c) ≤ potential h t (c :: cs) y)
    · simpa [finish, sign, hp] using (ih (y - c)).trans
        (by linarith : potential h t cs (y - c) ≤ potential h t (c :: cs) y)

/-- **Row energy.** Sum the squares of the coefficients of a single row over all columns.
It is zero precisely for a row of zeros.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, p. 22, states an additive tail for bounded averages. The squared row norm is the scale in
the signing guarantee proved here. -/
noncomputable def energy (A : List (I → ℝ)) (i : I) := (A.map fun c => (c i) ^ 2).sum

omit [Fintype I] in
private theorem gaussian (A : List (I → ℝ)) (i : I) (t : ℝ) :
    residual A i t ≤ exp (t ^ 2 * energy A i / 2) := by
  induction A with
  | nil => simp [residual, energy]
  | cons c cs ih =>
    simp only [residual, List.map_cons, List.prod_cons, energy, List.sum_cons]
    rw [mul_add, add_div, exp_add]
    apply mul_le_mul _ ih (List.prod_nonneg fun x hx => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact (cosh_pos _).le) (exp_pos _).le
    simpa [mul_pow, mul_assoc] using cosh_le_exp_half_sq (t * c i)

/-- **Simultaneous bound at arbitrary row tilts.** Let `β` assign positive row budgets summing
to at most one, and `t i≥0` be possibly different tilts. Set the signing weights to
`β i * exp(-t_i² V_i/2)`, where `V_i` is the squared row norm. For the single sign vector
returned from zero offsets, every row sum `D_i` then satisfies
`t_i |D_i| ≤ log(2/β_i) + t_i² V_i/2`. This allows nonuniform thresholds and row budgets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, pp. 60–61, and §2.2.3, Theorem 2.21, p. 22, motivate the method; the cosh calibration and
matrix inequality with these constants are established here. -/
theorem tilted (A : List (I → ℝ)) (β t : I → ℝ) (hβ : ∀ i, 0 < β i) (hs : ∑ i, β i ≤ 1)
    (ht : ∀ i, 0 ≤ t i) :
    let h i := β i * exp (-(t i ^ 2 * energy A i / 2))
    let D := finish A 0 (sign h t A 0)
    ∀ i, t i * |D i| ≤ log (2 / β i) + t i ^ 2 * energy A i / 2 := by
  intro h D
  have hp (i) : 0 < h i := mul_pos (hβ _) (exp_pos _)
  have initial : potential h t A 0 ≤ 1 := by
    refine le_trans (sum_le_sum fun i _ => ?_) hs
    simp only [Pi.zero_apply, mul_zero, cosh_zero, mul_one]
    calc
      h i * residual A i (t i) ≤ h i * exp (t i ^ 2 * energy A i / 2) :=
        mul_le_mul_of_nonneg_left (gaussian ..) (hp i).le
      _ = β i := by simp [h, exp_neg, ne_of_gt (exp_pos _)]
  have hsum := (sign_spec h t A 0).trans initial
  intro i
  have term : h i * cosh (t i * D i) ≤ 1 := (single_le_sum (f := fun j => h j * cosh (t j * D j))
    (fun j _ => mul_nonneg (hp j).le (cosh_pos _).le) (mem_univ i)).trans hsum
  have dom (x : ℝ) : exp |x| ≤ 2 * cosh x := by
    rw [cosh_eq]; cases le_total 0 x with
    | inl hx => rw [abs_of_nonneg hx]; linarith [exp_pos (-x)]
    | inr hx => rw [abs_of_nonpos hx]; linarith [exp_pos x]
  have d := mul_le_mul_of_nonneg_left (dom (t i * D i)) (hp i).le
  rw [abs_mul, abs_of_nonneg (ht i)] at d
  have e : exp (t i * |D i| - t i ^ 2 * energy A i / 2) ≤ 2 / β i := by
    apply (le_div_iff₀ (hβ i)).2
    rw [sub_eq_add_neg, exp_add]; dsimp [h] at term d; nlinarith
  rw [← exp_log (div_pos (by norm_num : (0 : ℝ) < 2) (hβ i))] at e
  have := exp_le_exp.mp e; linarith

omit [Fintype I] in
private theorem energy_nn (A : List (I → ℝ)) (i : I) : 0 ≤ energy A i := by
  induction A with
  | nil => simp [energy]
  | cons c cs ih => exact add_nonneg (sq_nonneg _) ih

omit [Fintype I] in
private theorem zero_row (A : List (I → ℝ)) (i : I) (hz : energy A i = 0)
    (y : I → ℝ) (r : Fin A.length → Bool) : finish A y r i = y i := by
  induction A generalizing y with
  | nil => rfl
  | cons c cs ih =>
    change (c i) ^ 2 + energy cs i = 0 at hz
    have e := energy_nn cs i
    have ec : c i = 0 := by nlinarith [sq_nonneg (c i)]
    have es : energy cs i = 0 := by simpa [ec] using hz
    rw [finish, ih es]; cases r 0 <;> simp [ec]

/-- **Calibrated signing algorithm.** For positive row budgets `β`, use the local tilt
`sqrt(2 log(2/βᵢ)/Vᵢ)`, where `Vᵢ` is the row's sum of squares, and the corresponding
exponential weights from `tilted`. Division is totalized, so a zero row receives tilt zero.
Return the signs, not merely their existence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, pp. 60–61. These row-dependent parameters for matrix signing are supplied here, not part
of Algorithm 3.17. -/
noncomputable def signing (A : List (I → ℝ)) (β : I → ℝ) : Fin A.length → Bool :=
  let t i := sqrt (2 * log (2 / β i) / energy A i)
  sign (fun i => β i * exp (-(t i ^ 2 * energy A i / 2))) t A 0

/-- **Simultaneous nonuniform discrepancy thresholds.** For positive row budgets `β` summing
to at most one, the deterministic signing satisfies every bound
$|D_i|\le\sqrt{2V_i\log(2/\beta_i)}$ at once. A zero-energy row has discrepancy zero regardless
of the other rows or any comparison ties. The logarithm is natural and equality is allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, pp. 60–61, and Theorem 2.21, p. 22. This row-scaled matrix bound and sign construction
are proved here rather than attributed to either source result. -/
theorem simultaneous (A : List (I → ℝ)) (β : I → ℝ) (hβ : ∀ i, 0 < β i) (hs : ∑ i, β i ≤ 1) :
    ∀ i, |finish A 0 (signing A β) i| ≤ sqrt (2 * energy A i * log (2 / β i)) := by
  let t i := sqrt (2 * log (2 / β i) / energy A i)
  intro i
  by_cases hz : energy A i = 0
  · simp [zero_row _ _ hz, hz]
  have hv : 0 < energy A i := lt_of_le_of_ne (energy_nn ..) (Ne.symm hz)
  have hb : β i ≤ 1 := (single_le_sum (f := β) (fun j _ => (hβ j).le) (mem_univ i)).trans hs
  have hl : 0 < log (2 / β i) := log_pos ((one_lt_div (hβ i)).2 (by linarith))
  have ht : 0 < t i := sqrt_pos.mpr (by positivity)
  have he : (t i) ^ 2 * energy A i = 2 * log (2 / β i) := by
    dsimp [t]; rw [sq_sqrt (by positivity), div_mul_cancel₀ _ hv.ne']
  have h := tilted A β t hβ hs (fun j => sqrt_nonneg _) i
  change t i * |finish A 0 (signing A β) i| ≤ log (2 / β i) + t i ^ 2 * energy A i / 2 at h
  have bound : |finish A 0 (signing A β) i| ≤ t i * energy A i := by
    apply (mul_le_mul_iff_right₀ ht).mp
    nlinarith only [he, h]
  apply bound.trans
  apply (le_sqrt (by positivity) (by positivity)).2
  calc
    (t i * energy A i) ^ 2 = (t i ^ 2 * energy A i) * energy A i := by ring
    _ ≤ 2 * energy A i * log (2 / β i) := le_of_eq (by rw [he]; ring)

/-- **Equal budgets for `m` rows.** For a nonempty finite row set of size `m`, choose budget
`1/m` per row. One sign vector bounds every row by `sqrt(2*Vᵢ*log(2m))`, without sampling
or an independent choice of a separate sign vector for each row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, p. 22, and §3.4.2, pp. 60–61. This uniform-budget specialization is for the matrix
discrepancy bound here. -/
theorem equal_budgets [Nonempty I] (A : List (I → ℝ)) (i : I) :
    |finish A 0 (signing A (fun _ => 1 / Fintype.card I)) i| ≤
      sqrt (2 * energy A i * log (2 * Fintype.card I)) := by
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  simpa [div_div_eq_mul_div] using simultaneous A (fun _ => 1 / Fintype.card I)
    (fun _ => by positivity) (by simp [hm.ne']) i

omit [Fintype I] in
/-- **Matrix interpretation of the returned signs.** Given any list of columns and any sign
word of the same length, `finish` adds exactly the signed row sum to each initial offset.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, pp. 60–61. The row-sum interpretation for this signing algorithm is specified and proved
here. -/
theorem finish_sum (A : List (I → ℝ)) (y : I → ℝ) (r : Fin A.length → Bool) (i : I) :
    finish A y r i = y i + ∑ j : Fin A.length, (if r j then (1 : ℝ) else -1) * A[j.val] i := by
  induction A generalizing y with
  | nil => simp [finish]
  | cons c cs ih =>
    rw [finish, ih]
    let f (j : Fin (cs.length + 1)) := (if r j then (1 : ℝ) else -1) * (c :: cs)[j.val] i
    refine Eq.trans ?_ (congrArg (y i + ·) (Fin.sum_univ_succ f)).symm
    have head : f 0 = (if r 0 then (1 : ℝ) else -1) * c i := rfl
    have tail (j : Fin cs.length) : f j.succ =
        (if Fin.tail r j then (1 : ℝ) else -1) * cs[j.val] i := rfl
    simp only [head, tail]
    cases r 0 <;> simp <;> ring

/-- **Matrix discrepancy signing.** For an `m` by `n` real matrix `a` with `m>0`, this
particular deterministic vector of `n` signs works for all `m` rows simultaneously. The
right side uses the actual squared row norm, not a common worst-row upper bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, pp. 60–61, supplies a conditional-expectation method; the matrix theorem and the
natural-log constant in the displayed inequality are proved here. -/
theorem matrix_bound {m n : ℕ} (hm : 0 < m) (a : Fin m → Fin n → ℝ) :
    let cols := List.ofFn fun j => fun i => a i j
    let r := signing cols (fun _ => 1 / m)
    ∀ i : Fin m, |∑ j : Fin n, (if r ⟨j.val, by simp [cols]⟩ then (1 : ℝ) else -1) * a i j| ≤
      sqrt (2 * (∑ j, (a i j) ^ 2) * log (2 * m)) := by
  intro cols r i
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h := equal_budgets cols i
  rw [finish_sum] at h
  have len : n = cols.length := by simp [cols]
  rw [← Fin.sum_congr' (fun j : Fin cols.length =>
    (if signing cols (fun _ => 1 / Fintype.card (Fin m)) j then (1 : ℝ) else -1) * cols[j.val] i)
    len] at h
  simpa [cols, r, energy, List.map_ofFn, Function.comp_def, List.sum_ofFn, Fin.cast] using h

end ConditionalDiscrepancySigning
