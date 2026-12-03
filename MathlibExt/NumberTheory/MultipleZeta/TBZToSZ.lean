/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoQuasiShuffle
public import MathlibExt.NumberTheory.MultipleZeta.OOZDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translation between Takeyama–Bradley–Zhao and Schlesinger–Zudilin qMZVs

For words whose numbered letters are all positive and whose first letter is not the number one,
TBZ evaluation agrees with the linear extension of SZ evaluation after translation. Conversely,
for SZ indices that are empty or have a positive first entry, SZ evaluation agrees with the
alternating TBZ translation. Both identities first hold at finite cutoffs, where the tails need
not satisfy the first-letter condition. The empty word contributes the unit.

## References

* Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
  pp. 1–41, Proposition 9(i)–(ii), p. 20. <https://math.colgate.edu/~integers/y6/y6.pdf>
* Benjamin Brindle, *Dualities of q-analogs of multiple zeta values*, Master's thesis,
  University of Hamburg (2021), Proposition 2.23, as cited by Brindle's Proposition 9.

The finite-cutoff argument follows the approach to the OOZ-to-SZ comparison in
`MathlibExt/NumberTheory/MultipleZeta/OOZDuality.lean` (`eval_cons`, `eval_tail`, `conversion`).
The reverse translation uses the same finite-cutoff argument as `tbz_partial_eq` in this file.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

/-- **Letters of the Takeyama–Bradley–Zhao model as qMZV data.** The letters of the TBZ model
are the symbol $\bar 1$ and the natural numbers $k \ge 1$. The letter $\bar 1$, with summand
$f(\bar 1, m) = q^m / (1 - q^m)$, is sent to the pair $(1, X)$, and the letter $k$, with
summand $f(k, m) = q^{(k-1)m} / (1 - q^m)^k$, is sent to the pair $(k, X^{k-1})$. Here a pair
$(k, Q)$ of a natural number and a rational polynomial stands for the summand
$Q(q^m) / (1 - q^m)^k$ of a general qMZV. The number $0$, which is not a letter of the
model, is sent to $(0, 1)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of the Takeyama–Bradley–Zhao model (`f(1̄, m)`, `f(k, m)`). -/
public noncomputable def tbzLetter : Option ℕ → ℕ × Polynomial ℚ
  | none => (1, Polynomial.X)
  | some k => (k, Polynomial.X ^ (k - 1))

/-- **Takeyama–Bradley–Zhao qMZVs.** For an index $(k_1, \dots, k_r)$ whose entries are the symbol
$\bar 1$ or natural numbers, the TBZ-qMZV is the general qMZV of the data obtained by replacing
each entry by its pair in the Takeyama–Bradley–Zhao letter encoding. When every natural-number
entry is at least $1$ and $k_1 \ne 1$, this is
$$\zeta_q^{TBZ}(k_1, \dots, k_r) = \sum_{m_1 > \cdots > m_r > 0} f(k_1, m_1) \cdots f(k_r, m_r),$$
with $f(\bar 1, m) = q^m / (1 - q^m)$ and $f(k, m) = q^{(k-1)m} / (1 - q^m)^k$; the empty index
gives $1$. For $k_1 = 1$, or when some entry is $0$, the value is a junk value.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of the Takeyama–Bradley–Zhao model. -/
public noncomputable def tbzQMZV (k : List (Option ℕ)) : ℚ⟦X⟧ :=
  qMZV (k.map tbzLetter)

/-- **TBZ-qMZV of the empty index.** The Takeyama–Bradley–Zhao qMZV of the empty index is $1$:
$\zeta_q^{\mathrm{TBZ}}(\varnothing) = 1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of the Takeyama–Bradley–Zhao model. -/
public theorem tbzQMZV_nil : tbzQMZV [] = 1 := by
  ext N
  rw [tbzQMZV, List.map_nil, coeff_qMZV_eq_coeff_partial [] (by simp) (Nat.lt_succ_self N),
    qMZVPartial_nil]

/-- **The TBZ model extends the BZ model.** For every index $(k_1, \dots, k_r)$ of natural
numbers, read as a TBZ index without the symbol $\bar 1$, the TBZ-qMZV equals the Bradley–Zhao
qMZV: $\zeta_q^{\mathrm{TBZ}}(k_1, \dots, k_r) = \zeta_q^{\mathrm{BZ}}(k_1, \dots, k_r)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of the Takeyama–Bradley–Zhao model. -/
public theorem tbzQMZV_map_some (k : List ℕ) : tbzQMZV (k.map some) = bzQMZV k := by
  simp only [tbzQMZV, bzQMZV, List.map_map]
  rfl

/-- **The map from TBZ words to SZ indices.** Words in the letters $\bar{1}$ and $k \in \mathbb{N}$
are sent to formal $\mathbb{Q}$-linear combinations of finite sequences of natural numbers (SZ
indices) letter by letter: the empty word goes to the empty index with coefficient $1$, and a
word $x w$ with first letter $x$ goes to the image of $w$ with a new first entry prepended to each
index, where $\bar{1}$ contributes the entry $1$ and a letter $k$ contributes the sum of the two
terms obtained with the entries $k$ and $k - 1$ (subtraction truncated at $0$, so the letter $0$
gives the entry $0$ with coefficient doubled). This is the map $U_{\mathrm{TBZ}}$ on words.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 9 (i) (the map `U_TBZ`). -/
public noncomputable def tbzToSZ : List (Option ℕ) → (List ℕ →₀ ℚ)
  | [] => Finsupp.single [] 1
  | none :: w => (tbzToSZ w).mapDomain (List.cons 1)
  | some k :: w => (tbzToSZ w).mapDomain (List.cons k) + (tbzToSZ w).mapDomain (List.cons (k - 1))

/-- **The TBZ-to-SZ map on the letter $\bar{1}$.** The map $U_{\mathrm{TBZ}}$ sends the one-letter
word $\bar{1}$ to the index $(1)$ with coefficient $1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 9 (i). -/
public theorem tbzToSZ_bar : tbzToSZ [none] = Finsupp.single [1] 1 := by
  simp [tbzToSZ]

open Finset

local notation "geom" => (fun m : ℕ => (X : ℚ⟦X⟧) ^ m * (1 - X ^ m)⁻¹)

/-- **Coefficients of TBZ-qMZVs at a finite cutoff.** If all numbered letters are positive and
if the initial letter is not the number $1$, the coefficient in degree $N$ can be computed by
truncating the outer summation index to $m < N+1$. -/
public theorem coeff_tbzQMZV_eq_coeff_partial (w : List (Option ℕ))
    (hw : ∀ j ∈ w, ∀ k ∈ j, 1 ≤ k) (hw₁ : w.head? ≠ some (some 1)) (N : ℕ) :
    coeff N (tbzQMZV w) = coeff N (qMZVPartial (w.map tbzLetter) (N + 1)) := by
  rw [tbzQMZV]
  apply coeff_qMZV_eq_coeff_partial _ _ (Nat.lt_succ_self N)
  cases w with
  | nil => simp
  | cons a w =>
    cases a with
    | none => simp [tbzLetter]
    | some k =>
      have hpos : 1 ≤ k := hw (some k) (by simp) k (by simp)
      have hne : k ≠ 1 := by simpa using hw₁
      have hpow : 0 < k - 1 := by omega
      simp [tbzLetter, Polynomial.coeff_X_pow, Nat.ne_of_lt hpow]

/-- **The TBZ letter for a bar.** The barred letter has denominator exponent $1$ and numerator
$X$. -/
public theorem tbzLetter_none : tbzLetter none = (1, Polynomial.X) := rfl

/-- **The TBZ letter for a number.** The numbered letter $k$ has denominator exponent $k$ and
numerator $X^{k-1}$, where the subtraction is truncated. -/
public theorem tbzLetter_some (k : ℕ) : tbzLetter (some k) = (k, Polynomial.X ^ (k - 1)) := rfl

private theorem tbz_numbered_weight {k m : ℕ} (hk : 1 ≤ k) (hm : 0 < m) :
    ((X : ℚ⟦X⟧) ^ m) ^ (k - 1) * ((1 - X ^ m)⁻¹) ^ k = geom m ^ k + geom m ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let x := (X : ℚ⟦X⟧) ^ m
  let d := (1 - x)⁻¹
  have h : (1 - x) * d = 1 := PowerSeries.mul_inv_cancel _ (by simp [x, hm.ne'])
  have hd : d = x * d + 1 := by linear_combination h
  change x ^ j * d ^ (j + 1) = (x * d) ^ (j + 1) + (x * d) ^ j
  rw [pow_succ d, pow_succ (x * d), mul_pow]
  calc
    _ = x ^ j * d ^ j * d := by ring
    _ = x ^ j * d ^ j * (x * d + 1) := congrArg (_ * ·) hd
    _ = _ := by ring

/-- **Translation of the empty TBZ word.** The empty word contributes the empty SZ index with
coefficient one. -/
public theorem tbzToSZ_nil : tbzToSZ [] = Finsupp.single [] 1 := rfl

/-- **Translation of a numbered first letter.** Prepend $k$ or $k-1$ to each translated index of
the tail and add the two combinations, with subtraction truncated at zero. -/
public theorem tbzToSZ_cons_some (k : ℕ) (w : List (Option ℕ)) :
    tbzToSZ (some k :: w) =
      (tbzToSZ w).mapDomain (List.cons k) + (tbzToSZ w).mapDomain (List.cons (k - 1)) := rfl

-- The tails need not be admissible: at a fixed cutoff each sum is finite.
private theorem tbz_partial_eq (w : List (Option ℕ)) (M : ℕ)
    (hw : ∀ j ∈ w, ∀ k ∈ j, 1 ≤ k) :
    qMZVPartial (w.map tbzLetter) M =
      Finsupp.linearCombination ℚ (fun v => szQMZVPartial v M) (tbzToSZ w) := by
  induction w generalizing M with
  | nil => simp [tbzToSZ_nil, qMZVPartial_nil, szQMZVPartial_nil]
  | cons a w ih =>
    have ht := fun j hj => hw j (List.mem_cons_of_mem a hj)
    have step (b : ℕ) :
        Finsupp.linearCombination ℚ (fun v => szQMZVPartial v M)
          ((tbzToSZ w).mapDomain (List.cons b)) =
          ∑ m ∈ Ioo 0 M, geom m ^ b * qMZVPartial (w.map tbzLetter) m := by
      rw [Finsupp.linearCombination_mapDomain]
      simp only [Finsupp.linearCombination_apply, Function.comp_apply, szQMZVPartial_cons,
        Finsupp.sum, smul_sum, mul_smul_comm, mul_sum, ih _ ht]
      rw [sum_comm]
    cases a with
    | none =>
      simp [List.map_cons, tbzLetter_none, qMZVPartial_cons, tbzToSZ, step]
    | some k =>
      have hk : 1 ≤ k := hw (some k) (by simp) k (by simp)
      simp only [List.map_cons, tbzLetter_some, qMZVPartial_cons, map_pow, Polynomial.aeval_X,
        tbzToSZ_cons_some, map_add, step, ← sum_add_distrib]
      apply sum_congr rfl
      intro m hm
      rw [tbz_numbered_weight hk (mem_Ioo.mp hm).1, add_mul]

/-- **TBZ-qMZVs in the SZ model.** Let $w = (w_1, \dots, w_r)$ be a TBZ word: each letter is
either $\bar 1$ or a natural number $k \ge 1$, and $w_1$ is not the number $1$. Let
$U_{TBZ}(w) = \sum_v c_v\, v$ be the formal $\mathbb{Q}$-linear combination of SZ indices obtained
by replacing each letter $\bar 1$ by $1$ and each letter $k$ by $k$ or by $k - 1$, summed over all
choices. Then the Takeyama–Bradley–Zhao qMZV of $w$ is the corresponding combination of
Schlesinger–Zudilin qMZVs: $\zeta_q^{TBZ}(w) = \sum_v c_v\, \zeta_q^{SZ}(v)$.

In block form, writing $\{a\}^d$ for $d$ copies of the letter $a$: for $d_1, \dots, d_s \ge 0$ and
$k_1, \dots, k_{s-1} \ge 1$ with $k_1 \ge 2$ if $d_1 = 0$,
$$
\zeta_q^{TBZ}(\{\bar 1\}^{d_1}, k_1, \{\bar 1\}^{d_2}, \dots, k_{s-1}, \{\bar 1\}^{d_s}) =
\sum_{\delta \in \{0,1\}^{s-1}} \zeta_q^{SZ}(\{1\}^{d_1}, k_1 - \delta_1, \{1\}^{d_2}, \dots,
k_{s-1} - \delta_{s-1}, \{1\}^{d_s}).
$$

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 9 (i) (`integers-2024-A6-prop-9`). -/
public theorem tbzQMZV_eq_sum_szQMZV_tbzToSZ (w : List (Option ℕ))
    (hw : ∀ j ∈ w, ∀ k ∈ j, 1 ≤ k) (hw₁ : w.head? ≠ some (some 1)) :
    tbzQMZV w = (tbzToSZ w).sum fun v c => c • szQMZV v := by
  ext N
  rw [coeff_tbzQMZV_eq_coeff_partial w hw hw₁, tbz_partial_eq _ _ hw]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    coeff_szQMZV_eq_coeff_partial]

/-- **The map $V_{TBZ}$ from SZ indices to TBZ words.** For an index $k = (k_1, \dots, k_r)$ of
natural numbers, $V_{TBZ}(k)$ is the formal $\mathbb{Q}$-linear combination of TBZ words (words in
the letters $\bar 1$ and $j \ge 1$; write $z_a$ for the one-letter word $a$) obtained by replacing
each letter $k_i = 0$ by $z_1 - z_{\bar 1}$ and each letter $k_i \ge 1$ by
$\sum_{j=1}^{k_i} (-1)^{k_i - j} z_{j'}$, where $j' = \bar 1$ for $j = 1$ and $j' = j$ otherwise,
and multiplying out by concatenation of words. The empty index goes to the empty word with
coefficient $1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 9 (ii) (the map `V_TBZ`). -/
public noncomputable def szToTBZ : List ℕ → (List (Option ℕ) →₀ ℚ)
  | [] => Finsupp.single [] 1
  | 0 :: k => (szToTBZ k).mapDomain (List.cons (some 1)) - (szToTBZ k).mapDomain (List.cons none)
  | (a + 1) :: k => ∑ j ∈ Finset.Icc 1 (a + 1),
      ((-1 : ℚ) ^ (a + 1 - j)) •
        (szToTBZ k).mapDomain (List.cons (if j = 1 then none else some j))

/-- **The map $V_{TBZ}$ on the index $(1)$.** The map $V_{TBZ}$ sends the SZ index $(1)$ to the
one-letter TBZ word $\bar 1$ with coefficient $1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 9 (ii). -/
public theorem szToTBZ_one : szToTBZ [1] = Finsupp.single [none] 1 := by
  simp [szToTBZ]

/-- **Coefficients of the translation of the empty index.** Only the empty TBZ word occurs,
with coefficient one. -/
public theorem szToTBZ_nil_apply (w : List (Option ℕ)) :
    szToTBZ [] w = if w = [] then 1 else 0 := by
  simp [szToTBZ, Finsupp.single_apply, eq_comm]

private theorem mapDomain_cons_apply_nil (f : List (Option ℕ) →₀ ℚ) (b : Option ℕ) :
    (f.mapDomain (List.cons b)) [] = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

private theorem mapDomain_cons_apply_cons (f : List (Option ℕ) →₀ ℚ) (b c : Option ℕ)
    (w : List (Option ℕ)) : (f.mapDomain (List.cons b)) (c :: w) = if b = c then f w else 0 := by
  by_cases h : b = c
  · subst b
    simp [Finsupp.mapDomain_apply_of_injective (List.cons_injective (a := c))]
  · rw [ite_eq_right h]
    exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨_, he⟩ => h (List.cons.inj he).1)

/-- **Coefficients of a nonempty SZ index in the TBZ translation.** The empty TBZ word has
coefficient zero. For a nonempty TBZ word multiply the translated tail's coefficient by the
first-letter weight. An SZ zero has weight $+1$ at the letter $1$, $-1$ at $\bar 1$, and zero
elsewhere. A positive SZ letter $a$ has weight $(-1)^{a-1}$ at $\bar 1$, $(-1)^{a-j}$ at
numbered letters $2 \le j \le a$, and zero elsewhere. -/
public theorem szToTBZ_cons_apply (a : ℕ) (k : List ℕ) (w : List (Option ℕ)) :
    szToTBZ (a :: k) w =
      match w with
      | [] => 0
      | b :: v =>
        (if a = 0 then if b = some 1 then 1 else if b = none then -1 else 0
         else match b with
           | none => (-1 : ℚ) ^ (a - 1)
           | some j => if 2 ≤ j ∧ j ≤ a then (-1 : ℚ) ^ (a - j) else 0) * szToTBZ k v := by
  cases w with
  | nil =>
    cases a <;> simp [szToTBZ, mapDomain_cons_apply_nil, Finset.sum_apply', Finsupp.smul_apply]
  | cons b v =>
    cases a with
    | zero =>
      cases b with
      | none => simp [szToTBZ, mapDomain_cons_apply_cons]
      | some j =>
        by_cases h : j = 1
        · simp [szToTBZ, mapDomain_cons_apply_cons, h]
        · simp [szToTBZ, mapDomain_cons_apply_cons, h, Ne.symm h]
    | succ a =>
      simp only [szToTBZ, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
        mapDomain_cons_apply_cons, Nat.succ_ne_zero, ite_false]
      cases b with
      | none =>
        rw [sum_eq_single 1]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      | some j =>
        change _ = (if 2 ≤ j ∧ j ≤ a + 1 then (-1 : ℚ) ^ (a + 1 - j) else 0) * szToTBZ k v
        by_cases hj : 2 ≤ j ∧ j ≤ a + 1
        · rw [ite_eq_left hj, sum_eq_single j]
          · have h : j ≠ 1 := by omega
            simp [h]
          · intro i _ hi
            by_cases hi' : i = 1 <;> simp [hi, hi']
          · exact fun h => (h (mem_Icc.mpr ⟨by omega, hj.2⟩)).elim
        · rw [ite_eq_right hj, zero_mul]
          refine sum_eq_zero fun i hi => ?_
          by_cases h : i = 1
          · simp [h]
          · have hne : i ≠ j := by
              intro hi'
              subst i
              exact hj ⟨by have := (mem_Icc.mp hi).1; omega, (mem_Icc.mp hi).2⟩
            simp [h, hne]


private noncomputable def tbzWeight (m : ℕ) (a : Option ℕ) : ℚ⟦X⟧ :=
  Polynomial.aeval (X ^ m : ℚ⟦X⟧) (tbzLetter a).2 * ((1 - X ^ m)⁻¹) ^ (tbzLetter a).1

private theorem tbzWeight_none (m : ℕ) : tbzWeight m none = geom m := by
  simp [tbzWeight, tbzLetter_none]

private theorem tbzWeight_some {j m : ℕ} (hj : 1 ≤ j) (hm : 0 < m) :
    tbzWeight m (some j) = geom m ^ j + geom m ^ (j - 1) := by
  simpa [tbzWeight, tbzLetter_some] using tbz_numbered_weight hj hm

-- Adding the next numbered letter changes all previous signs and leaves one new top term.
private theorem sum_tbzWeight (k : ℕ) {m : ℕ} (hm : 0 < m) :
    (∑ j ∈ Icc 1 (k + 1), ((-1 : ℚ) ^ (k + 1 - j)) •
      tbzWeight m (if j = 1 then none else some j)) = geom m ^ (k + 1) := by
  induction k with
  | zero => simp [tbzWeight_none]
  | succ k ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos _)]
    have hsign : (∑ j ∈ Icc 1 (k + 1), ((-1 : ℚ) ^ (k + 2 - j)) •
        tbzWeight m (if j = 1 then none else some j)) =
        -(∑ j ∈ Icc 1 (k + 1), ((-1 : ℚ) ^ (k + 1 - j)) •
          tbzWeight m (if j = 1 then none else some j)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [show k + 2 - j = k + 1 - j + 1 by have := (mem_Icc.mp hj).2; omega, pow_succ]
      simp
    rw [hsign, ih]
    simp [tbzWeight_some (by omega : 1 ≤ k + 2) hm]

-- No condition on the head is needed when the cutoff is finite.
private theorem sz_partial_eq (k : List ℕ) (M : ℕ) :
    szQMZVPartial k M =
      Finsupp.linearCombination ℚ (fun w => qMZVPartial (w.map tbzLetter) M) (szToTBZ k) := by
  induction k generalizing M with
  | nil => simp [szToTBZ, szQMZVPartial_nil, qMZVPartial_nil]
  | cons a k ih =>
    have step (b : Option ℕ) :
        Finsupp.linearCombination ℚ (fun w => qMZVPartial (w.map tbzLetter) M)
          ((szToTBZ k).mapDomain (List.cons b)) =
          ∑ m ∈ Ioo 0 M, tbzWeight m b * szQMZVPartial k m := by
      rw [Finsupp.linearCombination_mapDomain]
      have hcons (w : List (Option ℕ)) : qMZVPartial ((b :: w).map tbzLetter) M =
          ∑ m ∈ Ioo 0 M, tbzWeight m b * qMZVPartial (w.map tbzLetter) m := by
        cases h : tbzLetter b with
        | mk j Q => simp only [List.map_cons, h, qMZVPartial_cons, tbzWeight]
      simp only [Finsupp.linearCombination_apply, Function.comp_apply, hcons, Finsupp.sum,
        smul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      simp_rw [← mul_smul_comm]
      rw [← mul_sum]
      exact congrArg (tbzWeight m b * ·) (ih m).symm
    cases a with
    | zero =>
      rw [szToTBZ, map_sub, step, step, ← sum_sub_distrib, szQMZVPartial_cons]
      refine sum_congr rfl fun m hm => ?_
      rw [← sub_mul, tbzWeight_none, tbzWeight_some le_rfl (mem_Ioo.mp hm).1]
      simp
    | succ a =>
      rw [szToTBZ, map_sum, szQMZVPartial_cons]
      simp only [map_smul, step, smul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun m hm => ?_
      simp_rw [← smul_mul_assoc]
      rw [← sum_mul, sum_tbzWeight a (mem_Ioo.mp hm).1]

-- Recover admissible heads and a supported tail from the coefficient formula.
private theorem mem_support_szToTBZ_cons {a : ℕ} {k : List ℕ} {w : List (Option ℕ)}
    (hw : w ∈ (szToTBZ (a :: k)).support) :
    ∃ b v, w = b :: v ∧ v ∈ (szToTBZ k).support ∧ (∀ j ∈ b, 1 ≤ j) ∧
      (0 < a → b ≠ some 1) := by
  rw [Finsupp.mem_support_iff, szToTBZ_cons_apply] at hw
  cases w with
  | nil => exact (hw rfl).elim
  | cons b v =>
    have hv : v ∈ (szToTBZ k).support := Finsupp.mem_support_iff.mpr fun h => hw (by simp [h])
    refine ⟨b, v, rfl, hv, ?_, ?_⟩
    · cases b with
      | none => simp
      | some j =>
        have hj : 1 ≤ j := by
          by_contra! hz
          have hzero : j = 0 := by omega
          subst j
          exact hw (by by_cases ha : a = 0 <;> simp [ha])
        simpa using hj
    · intro ha h
      subst b
      exact hw (by simp [ha.ne'])

private theorem eq_nil_of_mem_support_szToTBZ_nil {w : List (Option ℕ)}
    (hw : w ∈ (szToTBZ []).support) : w = [] := by
  by_contra h
  exact (Finsupp.mem_support_iff.mp hw) (by simp [szToTBZ_nil_apply, h])

private theorem szToTBZ_support_letters {k : List ℕ} {w : List (Option ℕ)}
    (hw : w ∈ (szToTBZ k).support) : ∀ a ∈ w, ∀ j ∈ a, 1 ≤ j := by
  induction k generalizing w with
  | nil => simp [eq_nil_of_mem_support_szToTBZ_nil hw]
  | cons a k ih =>
    obtain ⟨b, v, rfl, hv, hb, _⟩ := mem_support_szToTBZ_cons hw
    simpa [List.mem_cons] using And.intro hb (ih hv)

private theorem szToTBZ_support_head {k : List ℕ} {w : List (Option ℕ)}
    (hk : ∀ a ∈ k.head?, 1 ≤ a) (hw : w ∈ (szToTBZ k).support) :
    w.head? ≠ some (some 1) := by
  cases k with
  | nil => simp [eq_nil_of_mem_support_szToTBZ_nil hw]
  | cons a k =>
    obtain ⟨b, v, rfl, _, _, hb⟩ := mem_support_szToTBZ_cons hw
    simpa using hb (hk a (by simp))

/-- **SZ-qMZVs in the TBZ model.** Let $k = (k_1, \dots, k_r)$ be an index of natural numbers
that is empty or has $k_1 \ge 1$. Let $V_{TBZ}(k) = \sum_w c_w\, w$ be the formal
$\mathbb{Q}$-linear combination of TBZ words (words in the letters $\bar 1$ and $j \ge 1$; write
$z_a$ for the one-letter word $a$) obtained by replacing each letter $k_i = 0$ by
$z_1 - z_{\bar 1}$ and each letter $k_i \ge 1$ by $\sum_{j=1}^{k_i} (-1)^{k_i - j} z_{j'}$, where
$j' = \bar 1$ for $j = 1$ and $j' = j$ otherwise, and multiplying out by concatenation of words.
Then the Schlesinger–Zudilin qMZV of $k$ is the corresponding combination of
Takeyama–Bradley–Zhao qMZVs: $\zeta_q^{SZ}(k) = \sum_w c_w\, \zeta_q^{TBZ}(w)$, that is,
$\zeta_q^{SZ}(k) = \zeta_q^{TBZ}(V_{TBZ}(k))$ with $\zeta_q^{TBZ}$ extended
$\mathbb{Q}$-linearly.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 9 (ii) (`integers-2024-A6-prop-9`). -/
public theorem szQMZV_eq_sum_tbzQMZV_szToTBZ (k : List ℕ) (hk₁ : ∀ a ∈ k.head?, 1 ≤ a) :
    szQMZV k = (szToTBZ k).sum fun w c => c • tbzQMZV w := by
  ext N
  rw [coeff_szQMZV_eq_coeff_partial, sz_partial_eq]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  refine sum_congr rfl fun w hw => ?_
  rw [coeff_tbzQMZV_eq_coeff_partial w (szToTBZ_support_letters hw) (szToTBZ_support_head hk₁ hw)]

end

end MetaMathlibExt
