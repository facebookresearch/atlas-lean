/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.Probability.Streaming.AMSSketch

/-!
# The Flajolet–Martin bitmap sketch for distinct elements

Flajolet and Martin's probabilistic counting hashes each element `x` of a stream to an `L`-bit
integer `h(x)` and records in a bitmap `B[0 … L-1]` which positions `ρ(h(x))` of the least
significant `1`-bit occur. The bitmap depends only on the set of distinct elements. With `R` the
position of the least zero bit of `B`, the estimate of the number of distinct elements is
`2^R / φ`, where `φ = 0.77351…` is the constant of Flajolet and Martin's Theorem 3.A. Stochastic
averaging splits the elements among `k` bitmaps by a second hash value `h₀(x) ∈ [k]` and estimates
`(k / φ) 2^{R̄}`, with `R̄` the mean of the `k` least-zero positions.

## Main definitions

* `MathlibExt.Probability.Streaming.FlajoletMartin.rho`: the position `ρ(y)` of the least
  significant `1`-bit of `y`, with `ρ(0) = L`.
* `MathlibExt.Probability.Streaming.FlajoletMartin.bitmap` and
  `MathlibExt.Probability.Streaming.FlajoletMartin.leastZero`: the bitmap and its least zero `R`.
* `MathlibExt.Probability.Streaming.FlajoletMartin.phi`: the correction constant `φ`.
* `MathlibExt.Probability.Streaming.FlajoletMartin.estimate` and
  `MathlibExt.Probability.Streaming.FlajoletMartin.averagedEstimate`: the two estimators.
* `MathlibExt.Probability.Streaming.FlajoletMartin.distinctCount`: `F₀`, the number of values with
  positive frequency.
* `MathlibExt.Probability.Streaming.FlajoletMartin.IsAdmissibleLength`: Flajolet and Martin's
  choice of the bitmap length, `L > log₂(n/k) + 4`.

## Main results

* `MathlibExt.Probability.Streaming.FlajoletMartin.bitmap_apply` and
  `MathlibExt.Probability.Streaming.FlajoletMartin.bitmap_eq_of_toFinset_eq`: a bit is set
  exactly when some element of the stream has that `ρ`, so the bitmap depends only on the set of
  distinct elements.
* `MathlibExt.Probability.Streaming.FlajoletMartin.multipliable_phiFactor`: the infinite product
  in `φ` converges.

## Implementation notes

The hash functions are parameters: the definitions describe the sketch for every choice, and
Flajolet and Martin's probabilistic model, in which hashed values are uniform and independent,
is not part of them. A hash value is an element of `Fin (2 ^ L)`, an `L`-bit integer.

## References

* P. Flajolet and G. N. Martin, "Probabilistic counting algorithms for data base applications",
  *J. Comput. System Sci.* 31(2) (1985), 182–209: Section 2 (the basic counting procedure and
  the function `ρ`), Theorem 3.A (the constant `φ`), Section 3 (`λ(n) = (1/φ) 2^{R_n}`,
  stochastic averaging and Fig. 1, program PCSA) and Section 4, (41).
-/

@[expose] public section

open Real

namespace MathlibExt.Probability.Streaming.FlajoletMartin

/-- **Position of the least significant one bit.** For an integer $y \ge 0$, $\rho(y)$ is the
position of the least significant $1$-bit of $y$, the largest $j \ge 0$ with $2^j \mid y$, when
$y > 0$, and $\rho(0) = L$; positions start at $0$.

Source: P. Flajolet and G. N. Martin, "Probabilistic counting algorithms for data base
applications", J. Comput. System Sci. 31 (1985), Section 2 (the function $\rho$). -/
def rho (L y : ℕ) : ℕ := if y = 0 then L else padicValNat 2 y

/-- One step of the basic counting procedure: set bit $\rho(y)$ of the bitmap, or leave the bitmap
unchanged when $\rho(y) = L$. -/
def setBit {L : ℕ} (B : Fin L → Bool) (y : ℕ) : Fin L → Bool :=
  if hy : rho L y < L then Function.update B ⟨rho L y, hy⟩ true else B

/-- **Flajolet–Martin bitmap.** For a hash function $h$ with values in $L$-bit integers and a
stream $x_1, \dots, x_m$, the bitmap $B[0 \dots L-1]$ starts at $0^L$ and, for each arrival $x_t$,
sets $B[\rho(h(x_t))] \leftarrow 1$, leaving $B$ unchanged when $\rho(h(x_t)) = L$.

Source: P. Flajolet and G. N. Martin, "Probabilistic counting algorithms for data base
applications", J. Comput. System Sci. 31 (1985), Section 2 (the basic counting procedure). -/
def bitmap {α : Type*} (L : ℕ) (h : α → Fin (2 ^ L)) (l : List α) : Fin L → Bool :=
  l.foldl (fun B x => setBit B (h x).val) fun _ => false

private theorem foldl_setBit_apply {α : Type*} {L : ℕ} (h : α → Fin (2 ^ L)) (l : List α)
    (B₀ : Fin L → Bool) (i : Fin L) :
    l.foldl (fun B x => setBit B (h x).val) B₀ i = true ↔
      B₀ i = true ∨ ∃ x ∈ l, rho L (h x).val = i.val := by
  induction l generalizing B₀ with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    by_cases hx : rho L (h x).val < L
    · by_cases hi : i = ⟨rho L (h x).val, hx⟩
      · subst hi
        simp [setBit, hx]
      · have hne : rho L (h x).val ≠ i.val := fun he => hi (Fin.ext he.symm)
        simp only [setBit, hx, ↓reduceDIte, Function.update_of_ne hi, List.mem_cons,
          exists_eq_or_imp, hne, false_or]
    · have hne : rho L (h x).val ≠ i.val := fun he => hx (he ▸ i.isLt)
      simp only [setBit, hx, ↓reduceDIte, List.mem_cons, exists_eq_or_imp, hne,
        false_or]

/-- Bit $i$ of the Flajolet–Martin bitmap is set exactly when some element $x$ of the stream has
$\rho(h(x)) = i$. -/
theorem bitmap_apply {α : Type*} (L : ℕ) (h : α → Fin (2 ^ L)) (l : List α) (i : Fin L) :
    bitmap L h l i = true ↔ ∃ x ∈ l, rho L (h x).val = i.val := by
  rw [bitmap, foldl_setBit_apply]
  simp

/-- **The bitmap depends only on the set of distinct elements.** Two streams with the same set of
elements have the same Flajolet–Martin bitmap, whatever the multiplicities and the order of their
elements.

Source: P. Flajolet and G. N. Martin, "Probabilistic counting algorithms for data base
applications", J. Comput. System Sci. 31 (1985), Section 2 ("by construction, vector BITMAP only
depends on the set of hashed values and not on the particular frequency with which such values may
repeat themselves"). -/
theorem bitmap_eq_of_toFinset_eq {α : Type*} [DecidableEq α] (L : ℕ) (h : α → Fin (2 ^ L))
    {l l' : List α} (hl : l.toFinset = l'.toFinset) : bitmap L h l = bitmap L h l' := by
  funext i
  rw [Bool.eq_iff_iff, bitmap_apply, bitmap_apply]
  simp only [← List.mem_toFinset, hl]

open Classical in
/-- **Least zero bit of a bitmap.** For a bitmap $B[0 \dots L-1]$,
$R = \min\{j \ge 0 : B[j] = 0\}$, and $R = L$ if every bit is set.

Source: P. Flajolet and G. N. Martin, "Probabilistic counting algorithms for data base
applications", J. Comput. System Sci. 31 (1985), Section 2 (the position $R$ of the leftmost zero
in BITMAP, ranks starting at $0$) and Fig. 1 (the loop computing $R$, which stops at $L$). -/
noncomputable def leastZero {L : ℕ} (B : Fin L → Bool) : ℕ :=
  Nat.find (⟨L, Or.inl le_rfl⟩ : ∃ j, L ≤ j ∨ ∃ hj : j < L, B ⟨j, hj⟩ = false)

/-- **Factor of the product in $\varphi$.** For $p \ge 1$,
$\left[\frac{(4p+1)(4p+2)}{(4p)(4p+3)}\right]^{(-1)^{\nu(p)}}$, where $\nu(p)$ is the number of
ones in the binary representation of $p$.

Source: P. Flajolet and G. N. Martin, "Probabilistic counting algorithms for data base
applications", J. Comput. System Sci. 31 (1985), Theorem 3.A, with $\nu$ defined before Theorem
1. -/
noncomputable def phiFactor (p : ℕ) : ℝ :=
  (((4 * p + 1) * (4 * p + 2) : ℝ) / ((4 * p) * (4 * p + 3))) ^
    ((-1 : ℤ) ^ (Nat.digits 2 p).sum)

/-- **The Flajolet–Martin constant.**
$$\varphi = 2^{-1/2} e^{\gamma} \frac{2}{3}
  \prod_{p \ge 1} \left[\frac{(4p+1)(4p+2)}{(4p)(4p+3)}\right]^{(-1)^{\nu(p)}},$$
where $\gamma$ is Euler's constant and $\nu(p)$ is the number of ones in the binary
representation of $p$; the product converges (`multipliable_phiFactor`).

Source: P. Flajolet and G. N. Martin, "Probabilistic counting algorithms for data base
applications", J. Comput. System Sci. 31 (1985), Theorem 3.A, where the constant is stated as
$\varphi = 0.77351\ldots$. -/
noncomputable def phi : ℝ :=
  (Real.sqrt 2)⁻¹ * Real.exp eulerMascheroniConstant * (2 / 3) * ∏' p : ℕ, phiFactor (p + 1)

/-- The infinite product in the Flajolet–Martin constant converges. -/
theorem multipliable_phiFactor : Multipliable fun p : ℕ => phiFactor (p + 1) := by
  have hpos : ∀ p : ℕ, 0 < ((4 * ((p + 1 : ℕ) : ℝ) + 1) * (4 * ((p + 1 : ℕ) : ℝ) + 2)) /
      ((4 * ((p + 1 : ℕ) : ℝ)) * (4 * ((p + 1 : ℕ) : ℝ) + 3)) := fun p => by positivity
  refine Real.multipliable_of_summable_log (fun p => ?_) ?_
  · unfold phiFactor
    exact zpow_pos (hpos p) _
  · -- `|log (a ^ (±1))| = |log a| ≤ a - 1 = 2 / ((4p)(4p+3)) ≤ 1 / (p + 1) ^ 2`.
    refine Summable.of_norm_bounded (g := fun p : ℕ => 1 / ((p : ℝ) + 1) ^ 2) ?_ fun p => ?_
    · refine ((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun p => ?_
      push_cast
      ring
    · set x : ℝ := ((p + 1 : ℕ) : ℝ) with hx
      have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le p)
      set a : ℝ := ((4 * x + 1) * (4 * x + 2)) / ((4 * x) * (4 * x + 3)) with ha
      have ha1 : 1 ≤ a := by
        rw [ha, le_div_iff₀ (by positivity)]
        nlinarith
      have hlog : |Real.log a| ≤ a - 1 := by
        rw [abs_of_nonneg (Real.log_nonneg ha1)]
        linarith [Real.log_le_sub_one_of_pos (show 0 < a by linarith)]
      have hbound : a - 1 ≤ 1 / ((p : ℝ) + 1) ^ 2 := by
        have hxp : (p : ℝ) + 1 = x := by rw [hx]; push_cast; ring
        rw [hxp, ha, div_sub_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hzpow : Real.log (phiFactor (p + 1)) = (((-1 : ℤ) ^ (Nat.digits 2 (p + 1)).sum : ℤ) :
          ℝ) * Real.log a := by
        unfold phiFactor
        rw [Real.log_zpow]
      rw [Real.norm_eq_abs, hzpow, abs_mul]
      have hunit : |(((-1 : ℤ) ^ (Nat.digits 2 (p + 1)).sum : ℤ) : ℝ)| = 1 := by
        push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
      rw [hunit, one_mul]
      exact hlog.trans hbound

/-- **Flajolet–Martin estimate.** For a hash function $h$ with values in $L$-bit integers and a
stream, the estimate $2^R / \varphi$ of the number of distinct elements, where $R$ is the least
zero bit of the bitmap.

Source: P. Flajolet and G. N. Martin, "Probabilistic counting algorithms for data base
applications", J. Comput. System Sci. 31 (1985), Section 2 ($R$ as an indicator of $\log_2 n$,
with $\mathbb{E}(R) \approx \log_2 \varphi n$) and Section 3 (the values $\lambda(n) = (1/\varphi)
2^{\bar R_n}$). -/
noncomputable def estimate {α : Type*} (L : ℕ) (h : α → Fin (2 ^ L)) (l : List α) : ℝ :=
  2 ^ leastZero (bitmap L h l) / phi

/-- **Bitmaps of stochastic averaging.** For a hash function $h_0$ with values in $[k]$, a hash
function $h$ with values in $L$-bit integers and a stream, bitmap $B_j$ is the Flajolet–Martin
bitmap of the elements $x$ of the stream with $h_0(x) = j$: each arrival $x$ updates only the
bitmap $B_{h_0(x)}$, by setting its bit $\rho(h(x))$.

Flajolet and Martin take one hash function $\mathrm{hash}$, with $h_0(x) = \mathrm{hash}(x) \bmod m$
and $h(x) = \lfloor \mathrm{hash}(x) / m \rfloor$.

Source: P. Flajolet and G. N. Martin, "Probabilistic counting algorithms for data base
applications", J. Comput. System Sci. 31 (1985), Section 3 (stochastic averaging) and Fig. 1
(program PCSA). -/
def averagingBitmaps {α : Type*} (k L : ℕ) (h₀ : α → Fin k) (h : α → Fin (2 ^ L))
    (l : List α) : Fin k → Fin L → Bool :=
  fun j => bitmap L h (l.filter fun x => h₀ x = j)

/-- **Estimate of stochastic averaging.** With the $k$ bitmaps of stochastic averaging and their
least zero bits $R_1, \dots, R_k$, the estimate $(k / \varphi) \cdot 2^{\bar R}$, where
$\bar R = \frac1k \sum_{j=1}^k R_j$ (real powers).

The program PCSA of Flajolet and Martin outputs the integer part of this value.

Source: P. Flajolet and G. N. Martin, "Probabilistic counting algorithms for data base
applications", J. Comput. System Sci. 31 (1985), Section 3 ("$(1/\varphi) 2^A$ should be a
reasonable approximation of $n/m$", with $A$ the average (27)) and Fig. 1. -/
noncomputable def averagedEstimate {α : Type*} (k L : ℕ) (h₀ : α → Fin k) (h : α → Fin (2 ^ L))
    (l : List α) : ℝ :=
  (k / phi) * (2 : ℝ) ^ ((1 / (k : ℝ)) * ∑ j, (leastZero (averagingBitmaps k L h₀ h l j) : ℝ))

/-- **Number of distinct elements.** For a stream over $\{0, \dots, n-1\}$, $F_0$ is the number of
values $i$ with positive frequency $f_i$.

Source: introduced here, for the $F_0$ of P. Flajolet and G. N. Martin, "Probabilistic counting
algorithms for data base applications", J. Comput. System Sci. 31 (1985), Section 1 (the number of
distinct elements). -/
noncomputable def distinctCount {n : ℕ} (l : List (Fin n)) : ℕ :=
  (Finset.univ.filter fun i => 0 < AMS.freq l i).card

/-- The number of distinct elements is the number of elements of the stream's set. -/
theorem distinctCount_eq_card_toFinset {n : ℕ} (l : List (Fin n)) :
    distinctCount l = l.toFinset.card := by
  unfold distinctCount
  congr 1
  ext i
  simp [AMS.freq, List.count_pos_iff]

/-- **Admissible bitmap length.** For a universe of $n$ values and $k$ bitmaps, the length $L$ of
the bitmaps satisfies $L > \log_2(n/k) + 4$.

Source: P. Flajolet and G. N. Martin, "Probabilistic counting algorithms for data base
applications", J. Comput. System Sci. 31 (1985), Section 4, (41), where $n$ is the cardinality to
be counted; the size of the universe takes its place here. -/
def IsAdmissibleLength (n k L : ℕ) : Prop :=
  Real.logb 2 ((n : ℝ) / k) + 4 < L

end MathlibExt.Probability.Streaming.FlajoletMartin
