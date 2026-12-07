/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.BernoulliShift
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Tactic.Linarith
import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero

/-!
# Entropy of the time-zero partition of a Bernoulli shift

For the Bernoulli shift on a finite alphabet `S` with distribution `p`, the time-zero partition
`ξ = {[s] : s ∈ S}`, `[s] = {x | x 0 = s}`, refines under the shift into the partition into
cylinders of length `n`, whose atoms have measure `p(w₀) ⋯ p(w_{n-1})`. Its entropy is therefore
`n · H(p)`, so `h(σ, ξ) = H(p) = -∑ p(s) log p(s)`, and the Kolmogorov–Sinai entropy of the
Bernoulli shift is at least `H(p)`. This is the computation in the proof of O. Sarig, *Lecture
Notes on Ergodic Theory*, Proposition 4.6. The matching upper bound below uses approximation
by finite cylinders and does not require the general generator theorem.

## Main results

* `partitionEntropy_iterateJoin_timeZero`: `H(ξ ∨ σ⁻¹ξ ∨ ⋯ ∨ σ^{-(n-1)}ξ) = n · H(p)`.
* `entropyRel_timeZero`: `h(σ, ξ) = H(p)`.
* `ofReal_le_ksEntropy_shift`: `H(p) ≤ h(σ)`; in particular Bernoulli shifts with a
  non-degenerate distribution have positive entropy.
-/

@[expose] public section

namespace MathlibExt.Dynamics.Ergodic.BernoulliEntropy

open MeasureTheory Filter Topology
open MathlibExt.Dynamics.Ergodic.BernoulliShift MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open scoped ENNReal

variable {S : Type*}

/-- **Entropy of a product distribution on words.** If `a : S → ℝ` is a probability vector, then
`∑_{w ∈ Sⁿ} negMulLog (a(w₀) ⋯ a(w_{n-1})) = n · ∑_s negMulLog (a s)`: the entropy of `n`
independent letters is `n` times the entropy of one. -/
theorem sum_negMulLog_prod [Fintype S] {a : S → ℝ} (ha : ∑ s, a s = 1) (n : ℕ) :
    ∑ w : Fin n → S, Real.negMulLog (∏ k, a (w k)) = n * ∑ s, Real.negMulLog (a s) := by
  have hone : ∀ m : ℕ, ∑ w : Fin m → S, ∏ k, a (w k) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        ← Finset.mul_sum, ih, mul_one, ha]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hone, ih,
      ha]
    push_cast
    ring

variable [MeasurableSpace S]

/-- **Time-zero partition of the shift space.** The partition of `ℕ → S` into the cylinders
`[s] = {x | x 0 = s}`, `s ∈ S`, according to the symbol at time `0`. -/
def timeZeroPartition (s : S) : Set (ℕ → S) := {x | x 0 = s}

omit [MeasurableSpace S] in
/-- **Refinements of the time-zero partition are cylinders.** The atom of the word
`w : Fin n → S` in `ξ ∨ σ⁻¹ξ ∨ ⋯ ∨ σ^{-(n-1)}ξ` is the cylinder `{x | x k = w k for k < n}`. -/
theorem iterateJoin_timeZero (n : ℕ) (w : Fin n → S) :
    iterateJoin shift timeZeroPartition n w = {x | ∀ k : Fin n, x k = w k} := by
  ext x
  simp [iterateJoin, timeZeroPartition, shift_iterate_apply]

/-- **The time-zero partition is a measurable partition** of the shift space, for any measure. -/
theorem isMeasurablePartition_timeZero [MeasurableSingletonClass S]
    (μ : Measure (ℕ → S)) : IsMeasurablePartition μ (timeZeroPartition (S := S)) where
  measurableSet s := by
    change MeasurableSet ((fun x : ℕ → S => x 0) ⁻¹' {s})
    exact (measurable_pi_apply 0) (measurableSet_singleton s)
  aedisjoint s t hst := by
    have : timeZeroPartition s ∩ timeZeroPartition t = ∅ := by
      ext x
      simp only [timeZeroPartition, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hs ht
      exact hst ((show x 0 = s from hs).symm.trans ht)
    change μ (timeZeroPartition s ∩ timeZeroPartition t) = 0
    rw [this, measure_empty]
  measure_compl_iUnion := by
    have : (⋃ s, timeZeroPartition (S := S) s) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨x 0, rfl⟩
    rw [this, Set.compl_univ, measure_empty]

/-- **Measure of a cylinder under a product measure.** Under `p^ℕ`, the cylinder of the word
`w : Fin n → S` has measure `p {w 0} ⋯ p {w (n-1)}`. -/
theorem infinitePi_cylinder_word [MeasurableSingletonClass S] (p : Measure S)
    [IsProbabilityMeasure p] (n : ℕ) (w : Fin n → S) :
    (Measure.infinitePi fun _ : ℕ => p) {x | ∀ k : Fin n, x k = w k} = ∏ k, p {w k} := by
  classical
  set t : ℕ → Set S := fun i => if h : i < n then {w ⟨i, h⟩} else Set.univ
  have hset : {x : ℕ → S | ∀ k : Fin n, x k = w k} = Set.pi (Finset.range n : Set ℕ) t := by
    ext x
    constructor
    · intro hx i hi
      have hi' : i < n := by simpa using hi
      simp only [t, hi', dite_true]
      exact hx ⟨i, hi'⟩
    · intro hx k
      have := hx k (by simp)
      simpa [t, k.2] using this
  have ht : ∀ i ∈ Finset.range n, MeasurableSet (t i) := fun i _ => by
    simp only [t]; split_ifs
    · exact measurableSet_singleton _
    · exact MeasurableSet.univ
  rw [hset]
  refine (Measure.infinitePi_pi (μ := fun _ : ℕ => p) ht).trans ?_
  rw [← Fin.prod_univ_eq_prod_range (fun i => p (t i)) n]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [t, k.2]

variable [Fintype S] [MeasurableSingletonClass S]

/-- **Entropy of the refined time-zero partition.** For the Bernoulli shift with distribution
`p` on a finite alphabet, `H(ξ ∨ σ⁻¹ξ ∨ ⋯ ∨ σ^{-(n-1)}ξ) = n · H(p)` where
`H(p) = -∑ p(s) log p(s)` (the computation in the proof of O. Sarig, *Lecture Notes on Ergodic
Theory*, Proposition 4.6). -/
theorem partitionEntropy_iterateJoin_timeZero (p : Measure S) [IsProbabilityMeasure p]
    (n : ℕ) :
    partitionEntropy (Measure.infinitePi fun _ : ℕ => p)
        (iterateJoin shift timeZeroPartition n) =
      n * ∑ s, Real.negMulLog (p {s}).toReal := by
  have ha : ∑ s, (p {s}).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun s _ => measure_ne_top p _), sum_measure_singleton]
    simp
  rw [← sum_negMulLog_prod ha n]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [iterateJoin_timeZero, infinitePi_cylinder_word, ENNReal.toReal_prod]

/-- **Entropy of the Bernoulli shift relative to the time-zero partition.** For the Bernoulli
shift with distribution `p` on a finite alphabet and the time-zero partition `ξ`,
`h(σ, ξ) = H(p) = -∑ p(s) log p(s)`: the sequence `(1/n) H(ξ ∨ ⋯ ∨ σ^{-(n-1)}ξ)` is constant,
equal to `H(p)`, for `n ≥ 1`. -/
theorem entropyRel_timeZero (p : Measure S) [IsProbabilityMeasure p] :
    entropyRel (Measure.infinitePi fun _ : ℕ => p) shift timeZeroPartition =
      ENNReal.ofReal (∑ s, Real.negMulLog (p {s}).toReal) := by
  unfold entropyRel
  refine (tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => ?_).limsup_eq
  rw [partitionEntropy_iterateJoin_timeZero, mul_div_cancel_left₀]
  exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)

/-- **Lower bound for the entropy of a Bernoulli shift.** The Kolmogorov–Sinai entropy of the
Bernoulli shift with distribution `p` on a finite alphabet is at least
`H(p) = -∑ p(s) log p(s)`. The equality theorem below proves the matching upper bound directly
by finite-cylinder approximation (O. Sarig, *Lecture Notes on Ergodic Theory*, Proposition 4.6). -/
theorem ofReal_le_ksEntropy_shift (p : Measure S) [IsProbabilityMeasure p] :
    ENNReal.ofReal (∑ s, Real.negMulLog (p {s}).toReal) ≤
      ksEntropy (Measure.infinitePi fun _ : ℕ => p) shift := by
  classical
  set e := Fintype.equivFin S
  set ξ : Fin (Fintype.card S) → Set (ℕ → S) := fun i => timeZeroPartition (e.symm i)
  have hξ : IsMeasurablePartition (Measure.infinitePi fun _ : ℕ => p) ξ := by
    have h0 := isMeasurablePartition_timeZero (S := S) (Measure.infinitePi fun _ : ℕ => p)
    refine ⟨fun i => h0.measurableSet _, fun i j hij => h0.aedisjoint (e.symm.injective.ne hij), ?_⟩
    have : (⋃ i, ξ i) = ⋃ s, timeZeroPartition s :=
      e.symm.surjective.iUnion_comp (fun s => timeZeroPartition (S := S) s)
    rw [this]
    exact h0.measure_compl_iUnion
  have hrel : entropyRel (Measure.infinitePi fun _ : ℕ => p) shift ξ =
      entropyRel (Measure.infinitePi fun _ : ℕ => p) shift timeZeroPartition := by
    unfold entropyRel partitionEntropy
    congr 1
    funext n
    congr 2
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e.symm) _ _ fun w => ?_
    simp only [iterateJoin, ξ, Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_def]
    rfl
  rw [← entropyRel_timeZero, ← hrel]
  exact entropyRel_le_ksEntropy shift hξ

end MathlibExt.Dynamics.Ergodic.BernoulliEntropy

namespace MathlibExt.Dynamics.KolmogorovSinaiWanted

open MeasureTheory ProbabilityTheory Filter Topology Finset
open MathlibExt.Dynamics.Ergodic.BernoulliShift MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open MathlibExt.Dynamics.Ergodic.BernoulliEntropy
open scoped ENNReal

private def PrefixDetermined {S : Type*} (L : ℕ) (A : Set (ℕ → S)) : Prop :=
  ∀ x y, (∀ j < L, x j = y j) → (x ∈ A ↔ y ∈ A)

private theorem exists_prefix_approx {S : Type*} [MeasurableSpace S]
    (p : Measure S) [IsProbabilityMeasure p] {A : Set (ℕ → S)} (hA : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set (ℕ → S), (∃ L, PrefixDetermined L B) ∧ MeasurableSet B ∧
      (Measure.infinitePi fun _ : ℕ => p) (symmDiff B A) < ENNReal.ofReal ε := by
  set μ := Measure.infinitePi fun _ : ℕ => p
  obtain ⟨B, hBC, hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
    isSetRing_measurableCylinders
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
    generateFrom_measurableCylinders.symm hA (ENNReal.ofReal_pos.2 hε)
  obtain ⟨s, D, hD, rfl⟩ := (mem_measurableCylinders _).1 hBC
  refine ⟨_, ⟨s.sup id + 1, ?_⟩, MeasurableSet.cylinder (α := fun _ : ℕ => S) s hD, hd⟩
  intro x y hxy
  have he : (fun i : s => x i) = fun i : s => y i := by
    funext i
    exact hxy i (Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property))
  change (fun i : s => x i) ∈ D ↔ (fun i : s => y i) ∈ D
  rw [he]

private theorem prefix_refines_signatures {S : Type*} {r L : ℕ} {B : Fin r → Set (ℕ → S)}
    (hB : ∀ i, PrefixDetermined L (B i)) (n : ℕ) :
    let η : (Fin r → Bool) → Set (ℕ → S) := fun s => ⋂ i, if s i then B i else (B i)ᶜ
    ∃ select : (Fin (n + L) → S) → (Fin n → Fin r → Bool),
      ∀ w, iterateJoin shift timeZeroPartition (n + L) w ⊆ iterateJoin shift η n (select w) := by
  classical
  let η : (Fin r → Bool) → Set (ℕ → S) := fun s => ⋂ i, if s i then B i else (B i)ᶜ
  have hselect (w : Fin (n + L) → S) : ∃ v : Fin n → Fin r → Bool,
      iterateJoin shift timeZeroPartition (n + L) w ⊆ iterateJoin shift η n v := by
    by_cases hw : (iterateJoin shift timeZeroPartition (n + L) w).Nonempty
    · obtain ⟨x, hx⟩ := hw
      refine ⟨fun k i => decide (shift^[k.val] x ∈ B i), fun y hy => ?_⟩
      rw [iterateJoin_timeZero] at hx hy
      change y ∈ ⋂ k : Fin n, shift^[k.val] ⁻¹' (η fun i => decide (shift^[k.val] x ∈ B i))
      apply Set.mem_iInter.2
      intro k
      change shift^[k.val] y ∈ ⋂ i, if decide (shift^[k.val] x ∈ B i) then B i else (B i)ᶜ
      apply Set.mem_iInter.2
      intro i
      have hsame : (shift^[k.val] x ∈ B i) ↔ (shift^[k.val] y ∈ B i) := by
        refine hB i _ _ ?_
        intro j hj
        simp only [shift_iterate_apply]
        have hk : k.val < n := k.isLt
        have hjk : j + k.val < n + L := by omega
        exact (Set.mem_setOf.mp hx ⟨j + k.val, hjk⟩).trans
          (Set.mem_setOf.mp hy ⟨j + k.val, hjk⟩).symm
      by_cases hi : shift^[k.val] x ∈ B i
      · have hj := hsame.mp hi
        simp [hi, hj]
      · have hj : shift^[k.val] y ∉ B i := fun hyi => hi (hsame.mpr hyi)
        simp [hi, hj]
    · exact ⟨fun _ _ => false, fun y hy => (hw ⟨y, hy⟩).elim⟩
  choose select hsub using hselect
  exact ⟨select, hsub⟩

private theorem iterateJoin_pairwise_disjoint {X ι : Type*} {T : X → X} {ξ : ι → Set X}
    (hξ : Pairwise fun a b => Disjoint (ξ a) (ξ b)) (n : ℕ) :
    Pairwise fun a b => Disjoint (iterateJoin T ξ n a) (iterateJoin T ξ n b) := by
  intro a b hab
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hab
  refine Set.disjoint_left.2 fun x hx hy => ?_
  change x ∈ ⋂ j : Fin n, T^[j.val] ⁻¹' ξ (a j) at hx
  change x ∈ ⋂ j : Fin n, T^[j.val] ⁻¹' ξ (b j) at hy
  exact Set.disjoint_left.1 (hξ hk) (Set.mem_iInter.1 hx k) (Set.mem_iInter.1 hy k)

private theorem ksEntropy_bernoulli_upper {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (p : Measure S) [IsProbabilityMeasure p] :
    ksEntropy (Measure.infinitePi fun _ : ℕ => p) (shift : (ℕ → S) → ℕ → S) ≤
      ENNReal.ofReal (∑ s, Real.negMulLog (p {s}).toReal) := by
  classical
  set μ : Measure (ℕ → S) := Measure.infinitePi fun _ : ℕ => p
  set h : ℝ := ∑ s, Real.negMulLog (p {s}).toReal
  have h₀ : 0 ≤ h := by
    have hn := partitionEntropy_nonneg μ (iterateJoin shift timeZeroPartition 1)
    simpa [partitionEntropy_iterateJoin_timeZero, μ, h] using hn
  have hT : MeasurePreserving (shift (S := S)) μ μ := measurePreserving_shift p
  unfold ksEntropy
  refine iSup_le fun r => iSup_le fun ξ => iSup_le fun hξ => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  let C : Set (Set (ℕ → S)) := {B | ∃ L, PrefixDetermined L B}
  obtain ⟨B, hBC, hη, hd, happrox⟩ := exists_signaturePartition_of_approx hξ C
    (fun i δ hδ => exists_prefix_approx p (hξ.measurableSet i) hδ) hε'
  let η : (Fin r → Bool) → Set (ℕ → S) := fun s => ⋂ i, if s i then B i else (B i)ᶜ
  have hB₀ : ∀ i, ∃ L, PrefixDetermined L (B i) := hBC
  choose Ls hLs using hB₀
  let L := (Finset.univ : Finset (Fin r)).sup Ls
  have hB (i : Fin r) : PrefixDetermined L (B i) := by
    intro x y hxy
    exact hLs i x y fun j hj => hxy j (hj.trans_le (Finset.le_sup (Finset.mem_univ i)))
  have hbound (n : ℕ) :
      partitionEntropy μ (iterateJoin shift ξ n) ≤ n * (h + ε) + (L : ℝ) * h := by
    obtain ⟨select, hsub⟩ := prefix_refines_signatures hB n
    have hcoarse : partitionEntropy μ (iterateJoin shift η n) ≤ (n + L : ℕ) * h := by
      have hfine := isMeasurablePartition_iterateJoin hT
        (isMeasurablePartition_timeZero (S := S) μ) (n + L)
      have hm := partitionEntropy_le_of_disjoint_refinement
        (measurableSet_iterateJoin hT.measurable hη.measurableSet n)
        (iterateJoin_pairwise_disjoint hd n) hfine select hsub
      simpa only [μ, h, partitionEntropy_iterateJoin_timeZero] using hm
    have hcmp := partitionEntropy_iterateJoin_le hT hξ hη n
    have herr := mul_le_mul_of_nonneg_left happrox.le (Nat.cast_nonneg (α := ℝ) n)
    push_cast at hcoarse
    nlinarith only [hcoarse, hcmp, herr]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((h + ε) + ((L : ℝ) * h) / n))
      atTop (𝓝 (ENNReal.ofReal (h + ε))) := by
    apply ENNReal.tendsto_ofReal
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat ((L : ℝ) * h)).const_add
      (h + (ε : ℝ))
  have hrel : entropyRel μ shift ξ ≤ ENNReal.ofReal (h + ε) := by
    unfold entropyRel
    calc
      _ ≤ limsup (fun n : ℕ => ENNReal.ofReal ((h + ε) + ((L : ℝ) * h) / n)) atTop := by
        refine limsup_le_limsup ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        apply ENNReal.ofReal_le_ofReal
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        calc
          _ ≤ ((n : ℝ) * (h + ε) + (L : ℝ) * h) / n :=
            (div_le_div_iff_of_pos_right hn').2 (hbound n)
          _ = _ := by rw [add_div, mul_div_cancel_left₀ _ hn'.ne']
      _ = _ := hlim.limsup_eq
  rwa [ENNReal.ofReal_add h₀ (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal] at hrel

/-- **Entropy of a Bernoulli shift.** The one-sided Bernoulli shift on a finite alphabet `S`
with letter law `p` has Kolmogorov–Sinai entropy `-∑_{s ∈ S} p(s) log p(s)` (natural logarithm,
with zero-probability letters contributing zero). The lower bound uses the time-zero partition;
the upper bound approximates every finite measurable partition by finite-coordinate cylinders.

Source: O. Sarig, *Lecture Notes on Ergodic Theory*, Proposition 4.6 (stated with base-two logs). -/
public theorem ksEntropy_bernoulliShift {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (p : Measure S) [IsProbabilityMeasure p] :
    ksEntropy (Measure.infinitePi fun _ : ℕ => p) (shift : (ℕ → S) → ℕ → S) =
      ENNReal.ofReal (∑ s, Real.negMulLog (p {s}).toReal) :=
  le_antisymm (ksEntropy_bernoulli_upper p) (ofReal_le_ksEntropy_shift p)

end MathlibExt.Dynamics.KolmogorovSinaiWanted
