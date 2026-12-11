/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Counting
public import CSLibExt.MachineLearning.PACLearning.Occam
import Mathlib.Tactic.Linarith

/-!
# Generalization for small binary NAND circuits

We count distinct one-output functions rather than presentations of circuits. Labelling each
independent input by the target turns the sample into a product of labelled examples, to which
the finite-class version-space bound applies. No hypothesis-search procedure is needed.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 5.11, p. 213, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
We use the disagreement probability indicated by the learning interpretation, not the printed
comparison of two bit values. We impose the size budget on every candidate; the target itself
may be an arbitrary fixed labelling.
-/

public section

namespace Cslib.Circuits.NandPAC

open MeasureTheory Set MachineLearning.PACLearning
open scoped ENNReal

/-- **Binary NAND gate interpretation.** The only operation takes two ordered Boolean arguments
and returns the negation of their conjunction. There are no nullary gates in this signature.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 5.11, p. 213, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. -/
@[expose] def nand : Interpretation (⟨Unit, fun _ ↦ 2⟩ : Signature) Bool :=
  fun _ x ↦ !(x 0 && x 1)

/-- **Bounded NAND hypothesis count.** For nonnegative integers $n,s$, at most
$(n+s+1)^{2s+2}$ distinct Boolean functions on $n$ bits are computed by single-output circuits
with at most $s$ binary NAND gates. Each gate reads inputs or earlier gates; an output may
select an input directly. The bound counts functions, without counting equivalent circuits twice.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 5.11, p. 213, and Theorem 5.2, p. 188,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The explicit estimate uses CSLib's
one-output circuit convention. -/
theorem ncard_le (n s : ℕ) : (computableFunctions nand n s).ncard ≤ (n + s + 1) ^ (2 * s + 2) := by
  let a := n + s + 1
  have h := card_computableFunctions_mul_factorial_le_of_arity_le nand n s 2 (fun _ ↦ le_rfl)
  change _ ≤ (s + 1) * (max s (Nat.card Unit * a ^ 2)) ^ s * (n + s) at h
  have ha : s ≤ a ^ 2 := by dsimp [a]; nlinarith [Nat.le_mul_self (n + s + 1)]
  rw [Nat.card_unique, one_mul, max_eq_right ha] at h
  calc
    _ ≤ _ := (Nat.le_mul_of_pos_right _ (Nat.factorial_pos s)).trans h
    _ ≤ a * (a ^ 2) ^ s * a := by gcongr <;> dsimp [a] <;> omega
    _ = a ^ (2 * s + 2) := by rw [← pow_mul, pow_add]; ring

/-- **Sample admitting a bad bounded circuit.** Fix a measure $D$ on $n$-bit inputs, a Boolean
target $f$, a gate budget $s$, a sample length $m$, and a risk threshold $ε$. The event consists of
input samples on which some single-output circuit using at most $s$ binary NAND gates agrees with
$f$ at every observation although the $D$-measure of the inputs where it disagrees with $f$ exceeds
$ε$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 5.11, p. 213, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The exercise motivates the probability-measure case. Here the target is arbitrary, the gate
budget applies to each candidate, and the error is disagreement mass rather than an order
comparison of output bits. -/
@[expose] def badSamples {n : ℕ} (D : Measure (Fin n → Bool)) (f : (Fin n → Bool) → Bool)
    (s m : ℕ) (ε : ℝ≥0∞) : Set (Fin m → Fin n → Bool) :=
  {x | ∃ h ∈ computableFunctions nand n s, ε < trueError D f h ∧ ∀ i, h (x i) = f (x i)}

/-- **Simultaneous finite-sample bound for NAND circuits.** Fix a probability distribution $D$
on $n$-bit inputs, any Boolean target $f$, and a nonnegative threshold $ε$ (possibly infinite).
Draw $m$ inputs independently from $D$ and label them by $f$. The probability that some circuit
with one output and at most $s$ binary NAND gates fits every label but has disagreement risk
above $ε$ is at most $(n+s+1)^{2s+2}\max\{1-ε,0\}^m$. No assumption that $f$ is computable
by such a circuit is required.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 5.11, p. 213, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
This parameterized statement uses disagreement risk and limits the size of every hypothesis. -/
theorem badSamples_le {n : ℕ} (D : Measure (Fin n → Bool)) [IsProbabilityMeasure D]
    (f : (Fin n → Bool) → Bool) (s m : ℕ) (ε : ℝ≥0∞) :
    Measure.pi (fun _ : Fin m ↦ D) (badSamples D f s m ε) ≤
      ((n + s + 1 : ℕ) : ℝ≥0∞) ^ (2 * s + 2) * (1 - ε) ^ m := by
  classical
  let H := (computableFunctions nand n s).toFinite.toFinset
  let label (x : Fin n → Bool) := (x, f x)
  let Q := D.map label
  let B : Set (LabeledSample (Fin n → Bool) Bool m) :=
    {S | ∃ h ∈ VersionSpace (H : ConceptClass _ _) S, ε < error Q h}
  have hpre : badSamples D f s m ε = (fun x i ↦ label (x i)) ⁻¹' B := by
    ext x
    have herr (h : (Fin n → Bool) → Bool) : trueError D f h = error Q h :=
      trueError_eq_error_map D Measurable.of_discrete h MeasurableSet.of_discrete
    simp only [badSamples, B, mem_ofPred_eq, mem_preimage, VersionSpace, Finset.mem_coe,
      H, Finite.mem_toFinset, label, herr]
    aesop
  rw [hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.pi_map_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)]
  refine (pi_exists_bad_consistent_le Q H (fun _ _ ↦ MeasurableSet.of_discrete) m ε).trans ?_
  have hc : H.card ≤ (n + s + 1) ^ (2 * s + 2) := by
    simpa only [H, ← Set.ncard_eq_toFinset_card] using ncard_le n s
  apply mul_le_mul_left
  exact_mod_cast hc

/-- **A sufficient sample size for one-percent disagreement in bounded NAND circuits.** Let $D$ be
any law on $n$ input bits and $f$ a fixed Boolean target. Suppose $2\le s$, $n\le s$, and
$m\ge 1400s\ln s$, where $\ln$ is the natural logarithm. With failure probability at most $1/1000$
over $m$ independent inputs with law $D$, every single-output binary NAND circuit with at most $s$
gates matching all the sampled labels has disagreement probability at most $1/100$ against $f$ under
$D$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 5.11, p. 213, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The explicit constant is sufficient, not claimed optimal. This formulation bounds candidates
by $s$ and corrects the printed comparison to disagreement. -/
theorem badSamples_le_one_thousandth {n s m : ℕ} (hn : n ≤ s) (hs : 2 ≤ s)
    (hm : 1400 * (s : ℝ) * Real.log s ≤ m)
    (D : Measure (Fin n → Bool)) [IsProbabilityMeasure D] (f : (Fin n → Bool) → Bool) :
    Measure.pi (fun _ : Fin m ↦ D) (badSamples D f s m (1 / 100)) ≤ 1 / 1000 := by
  let a : ℝ := n + s + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hn' : (n : ℝ) ≤ s := by exact_mod_cast hn
  have hslog : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by linarith)
  have hA : Real.log a ≤ 3 * Real.log (s : ℝ) := by
    have hpow : (2 : ℝ)^2 * s ≤ (s : ℝ)^2 * s :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hs' 2) (by positivity)
    have ha3 : a ≤ (s : ℝ)^3 := by dsimp [a]; nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log ha ha3
  have hB : Real.log 1000 ≤ 10 * Real.log (s : ℝ) := by
    have hpow := (by norm_num : (1000 : ℝ) ≤ 2 ^ 10).trans (pow_le_pow_left₀ (by norm_num) hs' _)
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by norm_num) hpow
  have hA0 : 0 ≤ Real.log a := Real.log_nonneg (by dsimp [a]; linarith)
  have eA : ((2 * s + 2 : ℕ) : ℝ) * Real.log a ≤ 9 * s * Real.log s := by
    calc
      _ ≤ (3 * s) * (3 * Real.log (s : ℝ)) :=
        mul_le_mul (by push_cast; linarith) hA hA0 (by positivity)
      _ = _ := by ring
  have eB : Real.log 1000 ≤ 5 * s * Real.log s :=
    hB.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hs') hslog])
  have he : a ^ (2 * s + 2) * Real.exp (-((1 / 100 : ℝ) * m)) ≤ 1 / 1000 := by
    rw [← Real.exp_log ha, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [show (1 / 1000 : ℝ) = Real.exp (-Real.log 1000) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring]
    apply Real.exp_le_exp.mpr
    linarith
  have hε : ENNReal.ofReal (1 / 100 : ℝ) = 1 / 100 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  calc
    _ ≤ _ := badSamples_le D f s m (1 / 100)
    _ ≤ ((n + s + 1 : ℕ) : ℝ≥0∞) ^ (2 * s + 2) *
        ENNReal.ofReal (Real.exp (-((1 / 100 : ℝ) * m))) := by
      gcongr
      rw [← hε]
      exact one_sub_ofReal_pow_le_ofReal_exp (by norm_num) _
    _ ≤ 1 / 1000 := by
      have hcast : ENNReal.ofReal a = ((n + s + 1 : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
      have hh := ENNReal.ofReal_le_ofReal he
      rw [ENNReal.ofReal_mul (pow_nonneg ha.le _), ENNReal.ofReal_pow ha.le, hcast,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1000)] at hh
      simpa using hh

end Cslib.Circuits.NandPAC
