/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalEntropy

/-!
# Successive cancellation for binary source compression

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3.2, Algorithms 16.3.1–2 and Lemma 16.3.3, pp. 316–317. The
book gives an $n\tau$ error bound for a polarizing matrix on a Bernoulli product source. Here
the sum of omitted true-prefix entropies bounds error for any source law and bijective binary
transform.
-/

@[expose] public section

namespace InformationTheory.SuccessiveCancellationSource

open Finset MeasureTheory Real
open scoped ENNReal

variable {n : ℕ} {Ω Z : Type*}

/-- **Prefix before a coordinate.** The prefix at $i$ contains exactly the bits with index $j<i$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3.2, Algorithm 16.3.2, p. 317 (prefix convention). -/
def priorBits (i : Fin n) (w : Fin n → Bool) : Fin i.val → Bool :=
  fun j ↦ w ⟨j.val, j.isLt.trans i.isLt⟩

/-- **Causal reconstruction.** Read $i\in S$ from the message and otherwise invoke the supplied
prediction rule on earlier reconstructed bits. Its argument contains no untransmitted source bit.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3.2, Algorithm 16.3.2, p. 317, uses prefix MAP decisions
outside the supplied set. This reconstruction step is defined for any supplied prefix
predictor. -/
def reconstruct (S : Finset (Fin n)) (guess : (i : Fin n) → (Fin i.val → Bool) → Bool)
    (msg : S → Bool) (i : Fin n) : Bool :=
  if h : i ∈ S then msg ⟨i,h⟩ else
    guess i (fun j ↦ reconstruct S guess msg ⟨j.val, j.isLt.trans i.isLt⟩)
termination_by i.val
decreasing_by exact j.isLt

/-- **First-error witness.** A word failure has an unsupplied error position whose entire
reconstructed prefix is correct. At that position, the guess based on the true prefix is wrong.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3.2, Lemma 16.3.3, p. 317, bounds polar decompression error by
a union over decisions. Here the first incorrect decision is isolated deterministically for an
arbitrary predictor and is shown to use a correct prefix. -/
theorem exists_first_error (S : Finset (Fin n)) (g : (i : Fin n) → (Fin i.val → Bool) → Bool)
    (w : Fin n → Bool) (hw : reconstruct S g (fun i ↦ w i) ≠ w) :
    ∃ i ∉ S, priorBits i (reconstruct S g (fun j ↦ w j)) = priorBits i w ∧
      g i (priorBits i w) ≠ w i := by
  classical
  let v := reconstruct S g (fun i ↦ w i)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
  have hex : ∃ i, v i ≠ w i := ⟨k,hk⟩
  let i := Fin.find _ hex
  have he : v i ≠ w i := Fin.find_spec hex
  have hprefix : priorBits i v = priorBits i w := by
    funext j
    exact not_ne_iff.mp (Fin.find_min hex (j := ⟨j.val, j.isLt.trans i.isLt⟩) j.isLt)
  have step : v i = if h : i ∈ S then w i else g i (priorBits i v) := by
    change reconstruct S g _ i = _
    rw [reconstruct]; rfl
  split at step
  · exact (he step).elim
  · exact ⟨i, ‹i ∉ S›, hprefix, fun e ↦ he (step.trans ((congrArg (g i) hprefix).trans e))⟩

/-- **Prefix-and-bit law.** Push the given source PMF through the transform and retain the true
prefix and the next bit. No product assumption is needed for this finite distribution.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3.2, Lemma 16.3.3, p. 317, uses true-prefix conditional
entropies of transformed Bernoulli inputs. Here the joint prefix-and-bit PMF is defined for an
arbitrary source and bijection.
-/
noncomputable def bitLaw (p : PMF Ω) (e : Ω ≃ (Fin n → Bool)) (i : Fin n) :
    PMF ((Fin i.val → Bool) × Bool) := p.map fun z ↦ (priorBits i (e z), e z i)

/-- **MAP bit.** Given a prefix, select the bit with larger joint mass; return false on ties,
including prefixes of mass zero.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3.2, Algorithms 16.3.1–2, pp. 316–317, for maximum-probability
prediction given the prefix. Returning false on ties is a convention of this definition. -/
noncomputable def mapBit (J : PMF (Z × Bool)) (z : Z) : Bool :=
  decide ((J (z,false)).toReal < (J (z,true)).toReal)

/-- **Successive cancellation source decompressor.** After reconstructing the transformed bits,
apply the inverse transform. The message contains only the coordinates in $S$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3.2, Algorithms 16.3.1–2, pp. 316–317, send selected
coordinates and invert a matrix after successive decisions. Here the decoder uses the inverse
of a supplied bijection and the prefix MAP rule for a general source PMF. -/
noncomputable def decompress (p : PMF Ω) (e : Ω ≃ (Fin n → Bool)) (S : Finset (Fin n))
    (msg : S → Bool) : Ω := e.symm (reconstruct S (fun i ↦ mapBit (bitLaw p e i)) msg)

private theorem atom_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (wrong : Prop) [Decidable wrong]
    (h : wrong → a ≤ c) : (if wrong then a else 0) ≤ -(a * logb 2 (a / (a+c))) := by
  rcases ha.eq_or_lt with he | hp
  · simp [← he]
  have hm : 0 < a+c := by linarith
  split_ifs with he
  · have hl := logb_le_logb_of_le one_lt_two (div_pos hp hm)
      (show a / (a+c) ≤ (2 : ℝ)⁻¹ by apply (div_le_iff₀ hm).2; linarith [h he])
    rw [logb_inv, logb_self_eq_one one_lt_two] at hl
    nlinarith [mul_le_mul_of_nonneg_left hl ha]
  · have hl := logb_nonpos one_lt_two (div_nonneg ha hm.le) (show a / (a+c) ≤ 1 by
      apply (div_le_iff₀ hm).2; linarith)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ha hl)

private theorem map_error_le [Fintype Z] (J : PMF (Z × Bool)) :
    J.toOuterMeasure {t | mapBit J t.1 ≠ t.2} ≤ ENNReal.ofReal (finiteConditionalEntropy J) := by
  classical
  let E : Set (Z × Bool) := {t | mapBit J t.1 ≠ t.2}
  have fin : J.toOuterMeasure E ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply_fintype, ENNReal.sum_ne_top]
    intro t _
    by_cases ht : t ∈ E <;> simp [ht, PMF.apply_ne_top]
  apply (ENNReal.le_ofReal_iff_toReal_le fin (finiteConditionalEntropy_nonneg J)).2
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun t _ ↦ by
    by_cases ht : t ∈ E <;> simp [ht, PMF.apply_ne_top]), Fintype.sum_prod_type,
    finiteConditionalEntropy, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro z _
  rw [← Finset.sum_neg_distrib, PMF.toReal_map_fst_apply,
    Fintype.sum_bool (fun b ↦ (J (z, b)).toReal)]
  apply Finset.sum_le_sum
  intro b _
  have term := atom_le (a := (J (z,b)).toReal) (c := (J (z,!b)).toReal) ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg (mapBit J z ≠ b) (by cases b <;> simp [mapBit]; grind)
  cases b <;> simpa [E, Set.indicator, add_comm, apply_ite] using term

/-- **Word error bound on true-prefix entropies.** Let $W$ be the transformed bit word of a source
draw. The probability of incorrect decompression is at most $\sum_{i\notin S} H(W_i\mid W_{<i})$,
hence at most $n\tau$ if each omitted coordinate has conditional entropy at most $\tau$ bits. The
transform can be any bijection: Bernoulli product sources and invertible binary matrices are
special cases.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.3.2, Lemma 16.3.3, p. 317, for the $n\tau$ bound with
transformed Bernoulli product bits. The entropy-sum form here covers an arbitrary source law
and bijective binary transform. -/
theorem failure_le_entropy (p : PMF Ω) (e : Ω ≃ (Fin n → Bool)) (S : Finset (Fin n)) :
    let failure := p.toOuterMeasure {z | decompress p e S (fun i ↦ e z i) ≠ z}
    failure ≤ ENNReal.ofReal (∑ i ∈ Sᶜ, finiteConditionalEntropy (bitLaw p e i)) ∧
    ∀ τ : ℝ, 0 ≤ τ → (∀ i ∉ S, finiteConditionalEntropy (bitLaw p e i) ≤ τ) →
      failure ≤ ENNReal.ofReal (n * τ) := by
  dsimp only
  let err (i : Fin n) : Set Ω := {z | mapBit (bitLaw p e i) (priorBits i (e z)) ≠ e z i}
  have he (i : Fin n) : p.toOuterMeasure (err i) ≤
      ENNReal.ofReal (finiteConditionalEntropy (bitLaw p e i)) := by
    have h := map_error_le (bitLaw p e i)
    rw [bitLaw, PMF.toOuterMeasure_map_apply] at h
    exact h
  have sub : {z | decompress p e S (fun i ↦ e z i) ≠ z} ⊆ ⋃ i ∈ Sᶜ, err i := by
    intro z hz
    have bad : reconstruct S (fun i ↦ mapBit (bitLaw p e i)) (fun i ↦ e z i) ≠ e z := by
      intro hw
      exact hz (by simp [decompress, hw])
    obtain ⟨i, hi, _, hm⟩ := exists_first_error _ _ _ bad
    exact Set.mem_iUnion₂.mpr ⟨i, mem_compl.mpr hi, hm⟩
  have bound := ((p.toOuterMeasure.mono sub).trans
    (measure_biUnion_finset_le (μ := p.toOuterMeasure) Sᶜ err)).trans (sum_le_sum fun i _ ↦ he i)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ finiteConditionalEntropy_nonneg _)] at bound
  refine ⟨bound, fun τ hτ hbits ↦ bound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  calc ∑ i ∈ Sᶜ, finiteConditionalEntropy (bitLaw p e i) ≤ Sᶜ.card • τ :=
         sum_le_card_nsmul _ _ _ (fun i hi ↦ hbits i (mem_compl.mp hi))
       _ ≤ n * τ := by
         rw [nsmul_eq_mul]
         exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using Sᶜ.card_le_univ)) hτ

end InformationTheory.SuccessiveCancellationSource
