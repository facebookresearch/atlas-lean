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
# Takeyama–Bradley–Zhao qMZVs in the Schlesinger–Zudilin model

For words whose numbered letters are all positive and whose first letter is not the number one,
TBZ evaluation agrees with the linear extension of SZ evaluation after translation. At a finite
cutoff the same comparison works even for tails starting with the number one. The empty word
contributes the unit.

## References

* Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
  pp. 1–41, Proposition 9(i), p. 20. <https://math.colgate.edu/~integers/y6/y6.pdf>
* Benjamin Brindle, *Dualities of q-analogs of multiple zeta values*, Master's thesis,
  University of Hamburg (2021), Proposition 2.23, as cited by Brindle's Proposition 9.

The finite-cutoff argument follows the approach to the OOZ-to-SZ comparison in
`MathlibExt/NumberTheory/MultipleZeta/OOZDuality.lean` (`eval_cons`, `eval_tail`, `conversion`).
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
public theorem tbzQMZV_nil : tbzQMZV [] = 1 := rfl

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

end

end MetaMathlibExt
