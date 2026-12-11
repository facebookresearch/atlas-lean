/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Very few bad random tapes from a supplied extractor

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.5, final item, p. 205. The exercise asks for error reduction with O(r)+ℓ random
bits and a bound on the number of bad tapes. The finite size calculations and explicit margins
here require the stated extractor assumptions; an efficient extractor or machine implementation is
not taken for granted.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Complexity.RareTapeAmplification

open Finset Real

variable {X Z S R : Type*}

/-- **Event fraction on a finite alphabet.** Divide the event size by the alphabet size.
This is a uniform probability for nonempty alphabets; on the empty alphabet it is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.5, p. 205, counts uniformly random bit tapes. Uniform fractions here also apply to
finite seed and old-coin alphabets. -/
noncomputable def freq [Fintype R] (event : Finset R) : ℝ :=
  event.card / (Fintype.card R : ℝ)

/-- **Ordinary extraction for flat inputs.** For finite seed and output alphabets and a target
event, compare the labeled incidence fraction from $K$ distinct rows with the output fraction.
All seeds are used in this count; the observer is not given the seed. This limited hypothesis
is implied by the usual extractor guarantee, since for $K>0$ each selected atom has mass $1/K$ on
nonempty alphabets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Theorem 6.36, pp. 195–198, supplies an explicit ordinary extractor. Here only its finite
event inequalities on flat row sets are required. -/
def Flat [Fintype S] [Fintype R] [DecidableEq R]
    (E : Z → S → R) (K : ℕ) (η : ℝ) : Prop := ∀ U : Finset Z, U.card = K → ∀ T : Finset R,
    |(∑ z ∈ U, freq (univ.filter fun s ↦ E z s ∈ T)) / K - freq T| ≤ η

/-- **Amplified answer from one starting tape.** For a finite seed alphabet, apply the old
algorithm to each generated
tape and return true only for a strict majority. A tie returns false. The seed enumeration
uses no extra random bits and need not produce independent old tapes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.5, p. 205, asks for randomness-efficient error reduction. This is the finite
strict-majority implementation analyzed here. -/
def answer [Fintype S] (E : Z → S → R) (run : X → R → Bool) (x : X) (z : Z) : Bool :=
  decide (Fintype.card S < 2 * #{s | run x (E z s) = true})

private lemma majority_miss [Fintype S] [Nonempty S] (f : S → Bool) (truth : Bool)
    (h : decide (Fintype.card S < 2 * #{s | f s = true}) ≠ truth) :
    1/2 ≤ freq (univ.filter (fun s ↦ f s ≠ truth)) := by
  classical
  let yes := univ.filter fun s ↦ f s = true
  have hc : yes.card + yesᶜ.card = Fintype.card S := by
    rw [card_compl]; have := card_le_univ yes; omega
  have hn : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  apply (le_div_iff₀ hn).mpr
  cases truth
  · have eqs : (univ.filter fun s ↦ f s ≠ false) = yes := by ext; simp [yes]
    rw [eqs]; change decide (Fintype.card S < 2 * yes.card) ≠ false at h
    have hs : Fintype.card S ≤ 2 * yes.card := by simp at h; omega
    have H : (Fintype.card S : ℝ) ≤ 2 * yes.card := by exact_mod_cast hs
    linarith
  · have eqs : (univ.filter fun s ↦ f s ≠ true) = yesᶜ := by ext; simp [yes]
    rw [eqs]; change decide (Fintype.card S < 2 * yes.card) ≠ true at h
    have hs : Fintype.card S ≤ 2 * yesᶜ.card := by simp at h; omega
    have H : (Fintype.card S : ℝ) ≤ 2 * yesᶜ.card := by exact_mod_cast hs
    linarith

/-- **A count, not merely a small error probability.** Assume finite starting, seed and output
alphabets, nonempty seeds, and ordinary flat extraction on sets of $K>0$ starts. On each input
with uniform old-tape error plus extractor error below half, fewer than $K$ starts fail.
The witness test is the input's bad old-tape set. No truth labels enter the algorithm or the
extractor, and the exceptional sets need not be shared.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.5, last item, p. 205, asks for a bound on choices of random bits. This finite strict
count uses uniform extraction on a subset of failing tapes. -/
theorem bad_count [Fintype Z] [Fintype S] [Nonempty S] [Fintype R] [DecidableEq R]
    (E : Z → S → R) (run : X → R → Bool) {K : ℕ} (hK : 0 < K) {η : ℝ} (he : Flat E K η)
    (x : X) (truth : Bool) (gap : freq (univ.filter fun r ↦ run x r ≠ truth) + η < 1 / 2) :
    #{z | answer E run x z ≠ truth} < K := by
  classical
  let B := univ.filter (fun r ↦ run x r ≠ truth)
  by_contra! fail
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq fail
  have lo : (K : ℝ) / 2 ≤ ∑ z ∈ U, freq (univ.filter fun s ↦ E z s ∈ B) := by
    have h z (hz : z ∈ U) := majority_miss (fun s ↦ run x (E z s)) truth ((mem_filter.mp (hu hz)).2)
    simpa only [sum_const, nsmul_eq_mul, hc, B, mem_filter, mem_univ, true_and, div_eq_mul_inv,
      one_mul] using sum_le_sum h
  have h := (abs_le.mp (he U hc B)).2
  have hi : (∑ z ∈ U, freq (univ.filter fun s ↦ E z s ∈ B)) / K ≤ freq B + η := by linarith
  have := (div_le_iff₀ (Nat.cast_pos.mpr hK)).mp hi
  change freq B + η < 1/2 at gap
  nlinarith [mul_lt_mul_of_pos_right gap (Nat.cast_pos.mpr hK : 0 < (K : ℝ))]

/-- **From the usual atom cap to the flat-table criterion.** For finite starting, seed and
output alphabets, assume that every nonnegative
normalized starting law with atoms at most $1/K$ has the ordinary extractor event bound. It
suffices to apply this guarantee to the uniform law on each selected set of exactly $K>0$ rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 6.36, p. 195, uses an extractor on min-entropy sources. Only this direction of the
specialization to size-$K$ subsets is needed for Problem 6.5, p. 205. -/
theorem of_capped [Fintype Z] [Fintype S] [Fintype R] [DecidableEq R]
    (E : Z → S → R) {K : ℕ} (hK : 0 < K) {η : ℝ}
    (he : ∀ p : Z → ℝ, (∀ z, 0 ≤ p z ∧ p z ≤ (K : ℝ)⁻¹) → ∑ z, p z = 1 → ∀ T,
      |(∑ z, p z * freq (univ.filter fun s ↦ E z s ∈ T)) - freq T| ≤ η) : Flat E K η := by
  classical
  intro U hc T; let p z := if z ∈ U then (K : ℝ)⁻¹ else 0
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hp z : 0 ≤ p z ∧ p z ≤ (K : ℝ)⁻¹ := by dsimp [p]; split_ifs <;> simp [hk.le]
  have hn : ∑ z, p z = 1 := by simp [p, hc, hk.ne']
  simpa [p, ite_mul, ← sum_filter, ← mul_sum, div_eq_inv_mul] using he p hp hn T

/-- **Binary tapes.** A tape of width $n$ holds $n$ fair bits in the uniform experiment. The
zero-bit tape space contains a single empty tape.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.5, p. 205, budgets random bits. These finite function types make the distinction
between a length and the number of tapes explicit. -/
abbrev Bits (n : ℕ) := Fin n → Bool

private def splitBits (r j : ℕ) : Bits (r + j) ≃ Bits r × Bits j :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow ..)

/-- **Truncate an overlong extractor output.** With finitely many seed labels, ordinary flat
extraction is preserved when
only the first $r$ of $r + j$ generated bits are passed to the old algorithm. Extra bits are
not charged as fresh randomness.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 6.36, p. 195, supplies at least half the entropy in output bits. This finite projection
implements use of exactly the $r$ required fair coins. -/
theorem truncate [Fintype S] {r j K : ℕ} (E : Z → S → Bits (r + j)) {η : ℝ}
    (he : Flat E K η) : Flat (fun z s i ↦ E z s (Fin.castAdd j i)) K η := by
  classical
  intro U hc T
  let e := splitBits r j
  let V := (T ×ˢ (univ : Finset (Bits j))).map e.symm.toEmbedding
  have memV (y : Bits (r + j)) : y ∈ V ↔ (fun i ↦ y (Fin.castAdd j i)) ∈ T := by
    rw [show (fun i ↦ y (Fin.castAdd j i)) = (e y).1 from rfl]; simp [V]
  have hV : freq V = freq T := by
    simp [freq, V, ← Fintype.card_congr e.symm, Fintype.card_prod]; field_simp
  simpa only [memV,hV] using he U hc V

/-- **A deterministic vote with a length-dependent tape budget.** The old algorithm may use
$r(x)$ bits on input $x$. With requested error exponent $l$, draw just $2r(x)+l$ bits. Use
the supplied table for the pair $(r(x),l)$, truncate its output, and enumerate the seed labels.
The table is shared by inputs having the same parameters, not tailored to the truth label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.5, last item, p. 205, asks for error reduction with $O(r)+l$ bits. This explicit
schedule uses $k=2r$ rather than constructing the extractor. -/
def amplify (r : X → ℕ) (run : (x : X) → Bits (r x) → Bool) (seed extra : ℕ → ℕ → ℕ)
    (table : (a l : ℕ) → Bits (2 * a + l) → Bits (seed a l) → Bits (a + extra a l))
    (x : X) (l : ℕ) (z : Bits (2 * r x + l)) : Bool :=
  answer (fun w s i ↦ table (r x) l w s (Fin.castAdd _ i)) (fun _ : Unit ↦ run x) () z

/-- **Separate error fraction and absolute tape count.** Let the old algorithm have uniform
error at most $1/3$ on each input and the supplied ordinary extractor have error $1/8$ at
entropy $2r$. For any input-dependent nonnegative integer $l$, the amplified vote has error
strictly below $2^{-l}$ on $q=2r+l$ bits, with strictly fewer than $2^{2r}$ bad tapes. With
$l=(2r)^{100}$ the same vote on the resulting $q$-bit tapes errs on fewer than $2^{q^{1/100}}$
choices. All counts and probabilities are per input, not one simultaneous exceptional set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.5, final item, p. 205, asks for both error reduction and the absolute tape bound.
Theorem 6.36, p. 195, gives explicit tables with output at least $k/2$ and logarithmic seed
length; here the tables are hypotheses, and these finite lengths, error margins and the exponent
$100$ in the choice of $l$ are specified. -/
theorem rare (r : X → ℕ) (run : (x : X) → Bits (r x) → Bool) (truth : X → Bool)
    (hbase : ∀ x, freq (univ.filter fun s ↦ run x s ≠ truth x) ≤ 1 / 3)
    (seed extra : ℕ → ℕ → ℕ)
    (table : (a l : ℕ) → Bits (2 * a + l) → Bits (seed a l) → Bits (a + extra a l))
    (he : ∀ a l, Flat (table a l) (2 ^ (2 * a)) (1 / 8)) (x : X) :
    let bad (l : ℕ) := univ.filter (fun z ↦ amplify r run seed extra table x l z ≠ truth x)
    (∀ l, (bad l).card < 2^(2 * r x) ∧ freq (bad l) < ((2 : ℝ)^l)⁻¹) ∧
    (let l := (2 * r x)^100; let q := 2 * r x + l
     ((bad l).card : ℝ) < (2 : ℝ)^((q : ℝ)^((1 : ℝ)/100))) := by
  intro bad
  have H l : (bad l).card < 2^(2 * r x) := by
    exact bad_count _ (fun _ : Unit ↦ run x) (by positivity) (truncate _ (he (r x) l)) ()
      (truth x) (by linarith [hbase x])
  constructor
  · intro l; refine ⟨H l, ?_⟩; rw [freq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, div_lt_iff₀ (by positivity), pow_add]
    rw [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]; exact_mod_cast H l
  · let a := 2 * r x
    have hq : ((a : ℝ)^100) ≤ (a + a^100 : ℕ) := by exact_mod_cast Nat.le_add_left (a^100) a
    have hex : (a : ℝ) ≤ ((a + a^100 : ℕ) : ℝ)^((1 : ℝ)/100) := by
      have h := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0 : ℝ) ≤ 1/100)
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg a)] at h; norm_num at h
      simpa only [Nat.cast_add, Nat.cast_pow] using h
    have hlt : ((bad (a^100)).card : ℝ) < (2 : ℝ)^a := by exact_mod_cast H (a^100)
    exact hlt.trans_le (by simpa only [← Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hex)

/-- **Count seed-indexed calls without deduplicating tapes.** For finitely many seed labels,
the first component counts yes
votes and the second counts old-algorithm evaluations. Two distinct seed labels each contribute
one call even when their generated tapes coincide. The starting tape is fixed in this count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.5, final item, p. 205, asks for polynomial-time amplification. This finite enumeration
counts calls, not the running time of the supplied procedures. -/
def tally [Fintype S] (E : Z → S → R) (run : X → R → Bool) (x : X) (z : Z) : ℕ × ℕ :=
  ∑ s, ((if run x (E z s) then 1 else 0), 1)

/-- **A logarithmic seed costs polynomially many evaluations, not more random bits.** For a
$q$-bit starting tape, assume $d\le c\lfloor\log_2(q + 1)\rfloor+b$ for constants $c,b$. The
vote obtained by tallying equals the amplified answer, and the number of calls is exactly
$2^d\le2^b(q + 1)^c$. In the rare-tape schedule $q=2r+(2r)^{100}$ this is polynomial in $r$
for fixed $c,b$; the only freshly sampled bits are the $q$ starting bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 6.36, p. 195, gives logarithmic seed length at constant error. The explicit evaluation
count here is conditional on a numerical seed-length bound. -/
theorem resources {q d c b : ℕ} (E : Bits q → Bits d → R) (run : X → R → Bool) (x : X)
    (z : Bits q) (hd : d ≤ Nat.log 2 (q + 1) * c + b) :
    let votes := tally E run x z
    decide (votes.2 < 2 * votes.1) = answer E run x z ∧ votes.2 = 2^d ∧
      votes.2 ≤ 2^b * (q + 1)^c := by
  intro votes
  have h1 : votes.1 = #{s | run x (E z s) = true} := by simp [votes, tally, Prod.fst_sum]
  have h2 : votes.2 = 2^d := by simp [votes, tally, Prod.snd_sum, Bits]
  refine ⟨by simp [answer,h1,h2,Bits], h2, ?_⟩
  rw [h2]; apply (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans
  rw [pow_add, pow_mul, mul_comm]; gcongr; exact Nat.pow_log_le_self 2 (by omega)

private lemma freq_bounds {A : Type*} [Fintype A] [Nonempty A] (T : Finset A) :
    0 ≤ freq T ∧ freq T ≤ 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · apply (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr; exact_mod_cast card_le_univ T

/-- **A finite extractor certificate allowing defective rows.** For nonempty finite seed and
output alphabets, suppose all but a designated set of starts send a uniform seed to uniform output.
On any flat set of $K>0$ rows
the statistical error is at most the size of the defective set divided by $K$. No constraint
is imposed on its rows. This criterion is used to test imperfect amplification examples.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.5, p. 205, asks about amplification using an extractor. This elementary sufficient
condition for small explicit finite tables is supplied here. -/
theorem defects [Fintype S] [Nonempty S] [Fintype R] [Nonempty R] [DecidableEq R]
    (E : Z → S → R) (B : Finset Z) {K : ℕ} (hK : 0 < K)
    (exactRow : ∀ z ∉ B, ∀ T, freq (univ.filter fun s ↦ E z s ∈ T) = freq T) :
    Flat E K (B.card / (K : ℝ)) := by
  classical
  intro U hc T
  let f z := freq (univ.filter fun s ↦ E z s ∈ T)
  have h z : |f z - freq T| ≤ if z ∈ B then 1 else 0 := by
    split_ifs with hz
    · have h1 := freq_bounds (univ.filter fun s ↦ E z s ∈ T); have h2 := freq_bounds T
      dsimp only [f]; rw [abs_le]; constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
    · simp [f, exactRow z hz T]
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  change |(∑ z ∈ U, f z) / K - freq T| ≤ _
  rw [div_sub' hk.ne', abs_div, abs_of_pos hk, div_le_div_iff_of_pos_right hk]
  have he : (K : ℝ) * freq T = ∑ _z ∈ U, freq T := by simp [hc]
  rw [he, ← sum_sub_distrib]; apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun z _ ↦ h z).trans; simp only [sum_boole]
  exact_mod_cast card_le_card (show U.filter (· ∈ B) ⊆ B from fun z hz ↦ (mem_filter.mp hz).2)

/-- **Polynomial enumeration in the original random-bit budget.** On the very-few-bad-tapes
schedule, a seed bound $d\le c\lfloor\log_2(q+1)\rfloor+b$ gives at most
$2^{b+c}(2r+1)^{100c}$ seed-indexed old-algorithm calls. This counts the actual vote's calls
without assuming unit cost for an extractor evaluation or a computation on the old tape.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.5, final item on p. 205, asks for polynomial time. The explicit polynomial here
accounts for enumeration alone on a supplied logarithmic-seed table. -/
theorem rare_cost {r d c b : ℕ} (E : Bits (2 * r + (2 * r) ^ 100) → Bits d → R) (run : X → R → Bool)
    (x : X) (z : Bits (2 * r + (2 * r) ^ 100))
    (hd : d ≤ Nat.log 2 (2 * r + (2 * r) ^ 100 + 1) * c + b) :
    (tally E run x z).2 ≤ 2 ^ (b + c) * (2 * r + 1) ^ (100 * c) := by
  have h := (resources E run x z hd).2.2
  let k := 2*r
  have small : k + 1 ≤ (k+1)^100 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < k+1) (by decide : 1 ≤ 100)
  have big : k^100 ≤ (k+1)^100 := Nat.pow_le_pow_left (by omega) _
  have hc : k+k^100+1 ≤ 2*(k+1)^100 := by omega
  apply h.trans; change 2^b * (k+k^100+1)^c ≤ 2 ^ (b + c) * (k+1) ^ (100 * c)
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc c)).trans_eq
  simp only [mul_pow, pow_add, pow_mul, Nat.mul_assoc]

end MathlibExt.Complexity.RareTapeAmplification
