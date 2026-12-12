/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.InformationMeasures
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
public import MathlibExt.Probability.IIDRepeatProbability
import Mathlib.Data.List.OfFn

/-!
# Entropy converse for exact extraction of fair bits

Reference: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
§§9.1–9.2, Definition 9.1 and the proof of Theorem 9.2, pp. 166–167.
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace InformationTheory.CoinExtraction

/-- **Uniform output given its length.** Any two binary strings of the same length have equal
probability. At each attainable length $k$, the conditional law is uniform on the $2^k$
strings of that length.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §9.1, Definition 9.1, condition 2. -/
def UniformGivenLength (q : PMF (List Bool)) : Prop :=
  ∀ u v : List Bool, u.length = v.length → q u = q v

/-- Equivalent normalized formula: every length-`k` string gets `2⁻ᵏ` of that length's mass. -/
private theorem uniformGivenLength_iff (q : PMF (List Bool)) : UniformGivenLength q ↔
    ∀ w : List Bool, q w = (q.map List.length) w.length / 2 ^ w.length := by
  classical
  constructor
  · intro h w
    let S := Finset.univ.image (List.ofFn : (Fin w.length → Bool) → List Bool)
    have hS (v : List Bool) : v ∈ S ↔ v.length = w.length := by
      constructor
      · rintro hv
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
        simp
      · intro heq
        have aux (n : ℕ) (l : List Bool) (hl : l.length = n) :
            ∃ x : Fin n → Bool, List.ofFn x = l := by
          subst n
          exact ⟨l.get, List.ofFn_get l⟩
        obtain ⟨x, hx⟩ := aux _ _ heq
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩
    apply (ENNReal.eq_div_iff (by positivity) (by finiteness)).2
    rw [PMF.map_apply]
    symm
    refine (tsum_eq_sum (s := S) ?_).trans ?_
    · intro v hv
      exact ite_eq_right (fun heq ↦ hv ((hS v).2 heq.symm))
    calc _ = ∑ _v ∈ S, q w := Finset.sum_congr rfl fun v hv ↦ by
           rw [ite_eq_left ((hS v).mp hv).symm, h v w ((hS v).mp hv)]
         _ = _ := by
           simp [S, Finset.card_image_of_injective _ List.ofFn_injective, nsmul_eq_mul]
  · intro h u v huv
    rw [h u, h v, huv]

private theorem atom_le_map {α β : Type*} (p : PMF α) (f : α → β) (x : α) :
    p x ≤ p.map f (f x) := by
  classical
  rw [PMF.map_apply]
  simpa using le_tsum (fun z ↦ if f x = f z then p z else 0) x

variable {α : Type*} [Fintype α]

/-- **Finite-source extraction bound.** For a deterministic map from a finite random source
to binary strings uniform given their length, the expected output length is at most the
entropy of the source in bits.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §9.2, proof of Theorem 9.2, for independent
Bernoulli inputs; the bound for an arbitrary finite source is proved here. -/
theorem expect_length_le_shannonEntropy [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (f : α → List Bool) (h : UniformGivenLength (p.map f)) :
    p.expect (fun x ↦ ((f x).length : ℝ)) ≤ shannonEntropy p := by
  rw [PMF.expect_eq_sum, shannonEntropy, le_div_iff₀ (Real.log_pos one_lt_two), Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  obtain hq := (uniformGivenLength_iff _).mp h (f x)
  have hm := (atom_le_map p f x).trans hq.le
  have hprob := ((p.map f).map List.length).coe_le_one (f x).length
  have bound : (p x).toReal ≤ (1 : ℝ) / 2 ^ (f x).length := by
    have hb : p x ≤ 1 / (2 : ℝ≥0∞) ^ (f x).length := hm.trans (by
      simp only [div_eq_mul_inv]; gcongr)
    simpa [ENNReal.toReal_div, ENNReal.toReal_pow] using ENNReal.toReal_mono (by finiteness) hb
  by_cases hz : (p x).toReal = 0
  · simp [hz]
  have hlog := Real.log_le_log (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)) bound
  rw [one_div, Real.log_inv, Real.log_pow] at hlog
  simp only [Real.negMulLog_def, mul_assoc, neg_mul]
  nlinarith [mul_le_mul_of_nonneg_left hlog (ENNReal.toReal_nonneg (a := p x))]

private theorem real_mass_sum (p : PMF α) : ∑ x, (p x).toReal = 1 := by
  have h : ∑ x, p x = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), h, ENNReal.toReal_one]

/-- Entropy in bits is additive for finite independent identically distributed samples. -/
private theorem shannonEntropy_iidTuple (p : PMF α) (n : ℕ) :
    shannonEntropy (p.iidTuple n) = n * shannonEntropy p := by
  induction n with
  | zero => simp [shannonEntropy]
  | succ n ih =>
    have split (x : α) (y : Fin n → α) : p.iidTuple (n + 1) (Fin.cons x y) =
        p x * p.iidTuple n y := by
      simp [Fin.prod_univ_succ]
    have step : shannonEntropy (p.iidTuple (n + 1)) =
        shannonEntropy p + shannonEntropy (p.iidTuple n) := by
      simp only [shannonEntropy, ← add_div]
      congr 1
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, split, ENNReal.toReal_mul, Real.negMulLog_mul,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, real_mass_sum, one_mul]
    rw [step, ih, Nat.cast_succ]; ring

/-- In particular a `PMF Bool` (a possibly biased coin) yields at most `n H(p)` fair bits. -/
private theorem expect_length_iid_le [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (n : ℕ)
    (f : (Fin n → α) → List Bool) (h : UniformGivenLength ((p.iidTuple n).map f)) :
    (p.iidTuple n).expect (fun x ↦ ((f x).length : ℝ)) ≤ n * shannonEntropy p :=
  (expect_length_le_shannonEntropy _ _ h).trans_eq (shannonEntropy_iidTuple p n)

/-- The upper asymptotic rate cannot exceed the entropy of an input symbol. -/
private theorem limsup_length_rate_le [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α)
    (f : (n : ℕ) → (Fin n → α) → List Bool)
    (h : ∀ n, UniformGivenLength ((p.iidTuple n).map (f n))) :
    limsup (fun n ↦ (p.iidTuple n).expect (fun x ↦ ((f n x).length : ℝ)) / n) atTop ≤
      shannonEntropy p := by
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) (fun n ↦
    div_nonneg ((p.iidTuple n).expect_nonneg (fun _ ↦ Nat.cast_nonneg _)) (Nat.cast_nonneg n)))
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply (div_le_iff₀ (by exact_mod_cast (show 0 < n by omega))).2
  simpa only [mul_comm (shannonEntropy p)] using expect_length_iid_le p n (f n) (h n)

/-- **Entropy upper bound for fair-bit extraction.** For independent binary inputs with
success probability $p$, if every output block is uniform given its length, the limit
superior of its expected length per input bit is at most $h_2(p)$.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §9.2, proof of Theorem 9.2, for an extractor in
the sense of Definition 9.1 and $0<p<1$; the cases $p=0,1$ and the version requiring
uniformity only at the given input law are proved here. -/
theorem limsup_coin_rate_le_binEntropy (p : PMF Bool) (f : (n : ℕ) → (Fin n → Bool) → List Bool)
    (h : ∀ n, UniformGivenLength ((p.iidTuple n).map (f n))) :
    limsup (fun n ↦ (p.iidTuple n).expect (fun x ↦ ((f n x).length : ℝ)) / n) atTop ≤
      Real.binEntropy (p true).toReal / Real.log 2 :=
  (limsup_length_rate_le p f h).trans_eq (shannonEntropy_eq_binEntropy_div_log_two p)

end InformationTheory.CoinExtraction
