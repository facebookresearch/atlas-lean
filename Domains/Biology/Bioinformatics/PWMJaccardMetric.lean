/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.PWMJaccard
import Mathlib.Tactic.FinCases

/-!
# Jaccard similarity of thresholded position weight matrices

The DNA alphabet is `Fin 4` in the order A, C, G, T; its complement is the involution `Fin.rev`.
`PWM.score` sums the entries of a real matrix along a word. We use `Alignment.Model.words` for
its threshold language and `Alignment.wordMass` for the sum of product probabilities. For an
aligned pair with positive union probability, zero distance means equality up to a null set,
even if some letters never occur.

The optimized similarity is defined for arbitrary letter laws. With strand symmetry and full
support its complement is the existing orbit distance. All integer translations and reflected
translations are included: a disjoint placement need not be worse than every overlapping one.

Source: I. E. Vorontsov, I. V. Kulakovskiy and V. J. Makeev, “Jaccard index based similarity
measure to compare transcription factor binding site models”, Algorithms for Molecular Biology
8 (2013), 23, Algorithm and Appendix. We use the all-integer-shifts version of the alignment.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Domains.Biology.Bioinformatics.PWMJaccardMetric

open Cslib.Bioinformatics.Motifs.PWM Cslib.Bioinformatics.Motifs.PWM.Alignment
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal symmDiff

/-- The letter law with prescribed nonnegative masses summing to one (Vorontsov et al.). -/
def letterLaw (p : Fin 4 → ℝ≥0) (hp : ∑ a, p a = 1) : PMF (Fin 4) :=
  PMF.ofFintype (fun a => (p a : ℝ≥0∞)) (by exact_mod_cast hp)

/-- The probability of scoring at least `t` under the i.i.d. letter law (Vorontsov et al.). -/
def thresholdPValue {w : ℕ} (p : PMF (Fin 4)) (W : Fin w → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  wordMass p {u | t ≤ score W u}

/-- Zero columns on either side preserve all score-event probabilities and all P-values under
any i.i.d. law (Vorontsov et al., Appendix, Lemma 1). -/
theorem padding_invariance {w : ℕ} (p : PMF (Fin 4)) (W : Fin w → Fin 4 → ℝ) (l r : ℕ) :
    (∀ s : Set ℝ, wordMass p {u | score (pad l r W) u ∈ s} = wordMass p {u | score W u ∈ s}) ∧
      ∀ t, thresholdPValue p (pad l r W) t = thresholdPValue p W t :=
  ⟨wordMass_pad p l r W, fun t => wordMass_pad p l r W (Ici t)⟩

/-- Equal A/T and C/G probabilities suffice for reverse complementation to preserve every
score-event probability and every P-value (Vorontsov et al., Appendix, Lemma 2). -/
theorem reverseComplement_invariance {w : ℕ} (p : PMF (Fin 4)) (hAT : p 0 = p 3)
    (hCG : p 1 = p 2) (W : Fin w → Fin 4 → ℝ) :
    (∀ s : Set ℝ, wordMass p {u | score (reverseComplement W) u ∈ s} =
      wordMass p {u | score W u ∈ s}) ∧
      ∀ t, thresholdPValue p (reverseComplement W) t = thresholdPValue p W t := by
  have h (a : Fin 4) : p a.rev = p a := by
    fin_cases a <;> first | exact hAT.symm | exact hCG.symm | exact hCG | exact hAT
  exact ⟨wordMass_reverseComplement p h W, fun t => wordMass_reverseComplement p h W (Ici t)⟩

/-- The two-sided i.i.d. sequence law with letter mass function `p` (Vorontsov et al.). -/
def sequenceLaw (p : PMF (Fin 4)) : Measure (ℤ → Fin 4) :=
  Measure.infinitePi fun _ => p.toMeasure

/-- The sequence law of an i.i.d. letter background has total mass one (Vorontsov et al.). -/
instance (p : PMF (Fin 4)) : IsProbabilityMeasure (sequenceLaw p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- The threshold event in the window starting at zero (Vorontsov et al.). -/
def cylinder (M : Model) : Clopens (ℤ → Fin 4) :=
  ⟨(fun x => x ∘ origin M.width) ⁻¹' M.words,
    (isClopen_discrete _).preimage (continuous_pi fun _ => continuous_apply _)⟩

/-- Pull an event back by an integer shift or a shift and strand reversal (Vorontsov et al.). -/
def place (g : DihedralGroup 0) (S : Clopens (ℤ → Fin 4)) : Clopens (ℤ → Fin 4) :=
  ⟨frame g ⁻¹' (S : Set _), S.isClopen.preimage (by
    cases g with
    | r k => exact continuous_pi fun j => continuous_apply _
    | sr k => exact continuous_pi fun j =>
        (continuous_of_discreteTopology (f := Fin.rev)).comp (continuous_apply _))⟩

/-- Fixed-alignment Jaccard similarity: intersection probability divided by union probability
(Vorontsov et al.). The ratio uses Lean's zero value if the union has zero mass. -/
def alignedIndex (p : PMF (Fin 4)) (S T : Clopens (ℤ → Fin 4)) : ℝ :=
  (sequenceLaw p).real ((S : Set _) ∩ T) / (sequenceLaw p).real ((S : Set _) ∪ T)

/-- Fixed-alignment Jaccard distance is one minus the fixed similarity (Vorontsov et al.). -/
def alignedDistance (p : PMF (Fin 4)) (S T : Clopens (ℤ → Fin 4)) : ℝ := 1 - alignedIndex p S T

/-- Under any i.i.d. law the aligned distance is symmetric and nonnegative, using the
zero-division convention on null unions (Vorontsov et al., fixed-alignment distance). -/
theorem aligned_symm_nonneg (p : PMF (Fin 4)) (S T : Clopens (ℤ → Fin 4)) :
    alignedDistance p S T = alignedDistance p T S ∧ 0 ≤ alignedDistance p S T := by
  constructor
  · unfold alignedDistance alignedIndex
    rw [inter_comm (S : Set (ℤ → Fin 4)) (T : Set (ℤ → Fin 4)),
      union_comm (S : Set (ℤ → Fin 4)) (T : Set (ℤ → Fin 4))]
  · by_cases hz : (sequenceLaw p).real ((S : Set (ℤ → Fin 4)) ∪ T) = 0
    · simp [alignedDistance, alignedIndex, hz]
    · exact sub_nonneg.mpr ((div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))).mpr
        (measureReal_mono (inter_subset_left.trans subset_union_left)))

/-- For a positive union, aligned distance vanishes exactly when the symmetric difference is
null. The i.i.d. law need not have full support (weighted Jaccard, Vorontsov et al.). -/
theorem aligned_zero_iff (p : PMF (Fin 4)) (S T : Clopens (ℤ → Fin 4))
    (hu : 0 < (sequenceLaw p).real ((S : Set _) ∪ T)) :
    alignedDistance p S T = 0 ↔ (sequenceLaw p).real ((S : Set _) ∆ T) = 0 := by
  have hd : (S : Set (ℤ → Fin 4)) ∆ (T : Set (ℤ → Fin 4)) =
      ((S : Set (ℤ → Fin 4)) ∪ (T : Set (ℤ → Fin 4))) \
        ((S : Set (ℤ → Fin 4)) ∩ (T : Set (ℤ → Fin 4))) := by
    ext x
    simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [alignedDistance, alignedIndex, sub_eq_zero, eq_comm (a := (1 : ℝ)), div_eq_one_iff_eq hu.ne',
    hd, measureReal_sdiff (inter_subset_left.trans subset_union_left)
      (S.isOpen.inter T.isOpen).measurableSet, sub_eq_zero, eq_comm]

/-- Three positive-mass aligned events satisfy the Jaccard triangle inequality for every
letter law, including laws with impossible letters (Vorontsov et al., Appendix). -/
theorem aligned_triangle (p : PMF (Fin 4)) (S T U : Clopens (ℤ → Fin 4))
    (hS : 0 < (sequenceLaw p).real S) (hT : 0 < (sequenceLaw p).real T)
    (hU : 0 < (sequenceLaw p).real U) :
    alignedDistance p S U ≤ alignedDistance p S T + alignedDistance p T U := by
  let f := fun V : Clopens (ℤ → Fin 4) => (sequenceLaw p).real V
  have hm : JaccardLattice.IsModularValuation f := fun V W =>
    (measureReal_union_add_inter (μ := sequenceLaw p) (s := (V : Set _))
      W.isOpen.measurableSet).symm
  have mono : Monotone f := fun _ _ h => measureReal_mono h
  exact JaccardLattice.jaccardDist_triangle_of_pos_unions hm mono (fun _ => measureReal_nonneg)
    S T U (hS.trans_le (mono le_sup_left)) (hT.trans_le (mono le_sup_left))
    (hU.trans_le (mono le_sup_right))

private theorem cylinder_pad (M : Model) (l r : ℕ) :
    cylinder (M.pad l r) = place (.r (l : ℤ)) (cylinder M) := by
  apply Clopens.ext
  ext x
  change M.threshold ≤ score (pad l r M.matrix) (x ∘ origin _) ↔
    M.threshold ≤ score M.matrix (frame (.r (l : ℤ)) x ∘ origin _)
  rw [score_pad]
  suffices h : (x ∘ origin _ ∘ inner l r) = (frame (.r (l : ℤ)) x ∘ origin M.width) by rw [← h]; rfl
  funext j
  change x (↑(l + j.val) : ℤ) = x ((l : ℤ) + j.val)
  rw [Nat.cast_add]

private theorem shift_mass (p : PMF (Fin 4)) (k : ℤ) (S : Set (ℤ → Fin 4)) (hS : MeasurableSet S) :
    (sequenceLaw p).real (frame (.r k) ⁻¹' S) = (sequenceLaw p).real S := by
  have hm : Measurable (frame (.r k)) := (continuous_pi fun j => continuous_apply _).measurable
  have he : (sequenceLaw p).map (frame (.r k)) = sequenceLaw p :=
    map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => p.toMeasure)
      (f := fun j => Int.add k j) (fun _ _ h => add_left_cancel h)
  rw [← map_measureReal_apply hm hS, he]

/-- Adding the same number of leading zero columns and any number of trailing zero columns to
aligned matrices preserves their distance for any i.i.d. law (Vorontsov et al., Lemma 3). -/
theorem aligned_padding (p : PMF (Fin 4)) (M N : Model) (l r s : ℕ) :
    alignedDistance p (cylinder (M.pad l r)) (cylinder (N.pad l s)) =
      alignedDistance p (cylinder M) (cylinder N) := by
  rw [cylinder_pad, cylinder_pad]
  unfold alignedDistance alignedIndex
  congr 1
  exact congrArg₂ (· / ·)
    (shift_mass p l _ ((cylinder M).isOpen.inter (cylinder N).isOpen).measurableSet)
    (shift_mass p l _ ((cylinder M).isOpen.union (cylinder N).isOpen).measurableSet)

/-- Supremum of the aligned intersection-to-union ratio over all integer shifts and both
orientations of the second model (all-shifts version of Vorontsov et al.). -/
def bestIndex (p : PMF (Fin 4)) (M N : Model) : ℝ :=
  ⨆ g : DihedralGroup 0, alignedIndex p (cylinder M) (place g (cylinder N))

private theorem index_eq_one_sub_dist (B : Background) (M N : Model) (g : DihedralGroup 0) :
    alignedIndex B.law (cylinder M) (place g (cylinder N)) =
      1 - dist (M.event B) (alignment B g (N.event B)) := by
  change _ = 1 - (1 - alignedIndex B.law (cylinder M) (place g (cylinder N)))
  ring

/-- With a positive strand-symmetric law, disjoint aligned windows have Jaccard similarity
`pq/(p+q-pq)`, where `p,q` are the unshifted P-values (Vorontsov et al., all shifts). -/
theorem alignedIndex_disjoint (B : Background) (M N : Model) (g : DihedralGroup 0)
    (hd : Disjoint (sites M 1) (sites N g)) :
    alignedIndex B.law (cylinder M) (place g (cylinder N)) =
      let p := thresholdPValue B.law M.matrix M.threshold
      let q := thresholdPValue B.law N.matrix N.threshold
      p * q / (p + q - p * q) := by
  rw [index_eq_one_sub_dist, disjoint_distance B M N g hd]
  exact sub_sub_cancel 1 _

/-- For positive strand-symmetric letter masses and nonempty threshold languages the optimized
orbit distance is `1 - bestIndex` (all-shifts version of Vorontsov et al.). -/
theorem one_sub_bestIndex (B : Background) (M N : Model) :
    1 - bestIndex B.law M N = distance B M N := by
  unfold bestIndex
  simp_rw [index_eq_one_sub_dist]
  exact (distance_eq_one_sub_max B M N).symm

/-- On nonempty models under a positive strand-symmetric law, one minus the all-shifts
similarity is a pseudometric; zero means word-set equality after padding and an optional
reverse complement (Vorontsov et al., Appendix, with all integer shifts). -/
theorem allShifts_metric (B : Background) :
    (∀ M : Model, 1 - bestIndex B.law M M = 0) ∧
    (∀ M N : Model, 1 - bestIndex B.law M N = 1 - bestIndex B.law N M) ∧
    (∀ M N O : Model, 1 - bestIndex B.law M O ≤
      (1 - bestIndex B.law M N) + (1 - bestIndex B.law N O)) ∧
    ∀ M N : Model, 1 - bestIndex B.law M N = 0 ↔ ∃ (flip : Bool) (l r l' r' : ℕ),
      (M.pad l r).SameWords ((if flip then N.reverseComplement else N).pad l' r') := by
  simp only [one_sub_bestIndex]
  obtain ⟨⟨h₀, hc, ht⟩, _⟩ := bindingModels_metric B
  exact ⟨h₀, hc, ht, distance_zero_iff_padded_words B⟩

/-- PWM-threshold pairs whose accepted words have the prescribed tail probability under `B`
(Vorontsov et al., Algorithm). -/
def modelsAtLevel (B : Background) (q : ℝ) : Set (Models B) :=
  {M | thresholdPValue B.law M.matrix M.threshold = q}

/-- For nonempty threshold languages at a fixed P-value under a full-support i.i.d. law with
`p(A) = p(T)` and `p(C) = p(G)`, the quotient distance is one minus the best all-shifts similarity.
Classes coincide exactly when the word sets agree after padding and an optional reverse complement
(Vorontsov et al., Appendix, with all integer shifts). -/
theorem fixedLevel_quotient (B : Background) (q : ℝ) (M N : modelsAtLevel B q) :
    dist (SeparationQuotient.mk M) (SeparationQuotient.mk N) = 1 - bestIndex B.law M.val N.val ∧
    (SeparationQuotient.mk M = SeparationQuotient.mk N ↔ ∃ (flip : Bool) (l r l' r' : ℕ),
      (M.val.pad l r).SameWords ((if flip then N.val.reverseComplement else N.val).pad l' r')) := by
  have hd : dist (SeparationQuotient.mk M) (SeparationQuotient.mk N) = distance B M.val N.val :=
    SeparationQuotient.dist_mk M N
  exact ⟨hd.trans (one_sub_bestIndex B M.val N.val).symm, by
    rw [← dist_eq_zero, hd]
    exact distance_zero_iff_padded_words B M.val N.val⟩

/-- The origin cylinder has the finite-word P-value of its defining matrix (Vorontsov et al.). -/
theorem cylinder_mass (p : PMF (Fin 4)) (M : Model) :
    (sequenceLaw p).real (cylinder M) = thresholdPValue p M.matrix M.threshold :=
  window_mass p (origin M.width) M.words

private theorem rotate_mass (p : PMF (Fin 4)) (M : Model) (k : ℤ) :
    (sequenceLaw p).real (place (.r k) (cylinder M)) = thresholdPValue p M.matrix M.threshold :=
  (shift_mass p k _ (cylinder M).isOpen.measurableSet).trans (cylinder_mass p M)

/-- For disjoint forward windows under *any* i.i.d. law, the aligned similarity is `ab/(a+b-ab)`
for the two tail probabilities. For a reverse-strand comparison, take the second matrix in its
reverse-complemented orientation before applying the formula (Vorontsov et al., all shifts). -/
theorem disjoint_shift_index (p : PMF (Fin 4)) (M N : Model) (k : ℤ)
    (hd : Disjoint (sites M 1) (sites N (.r k))) :
    alignedIndex p (cylinder M) (place (.r k) (cylinder N)) =
      let a := thresholdPValue p M.matrix M.threshold
      let b := thresholdPValue p N.matrix N.threshold
      a * b / (a + b - a * b) := by
  let E (U : Model) (j : ℤ) : Set (sites U (.r j) → Fin 4) :=
    {v | (fun i : Fin U.width => v ⟨position (.r j) i.val,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) ∈ U.words}
  have hM : (fun x : ℤ → Fin 4 => (sites M (.r (0 : ℤ))).restrict x) ⁻¹' E M 0 =
      (cylinder M : Set (ℤ → Fin 4)) := by
    ext x
    change (fun i : Fin M.width => x ((0 : ℤ) + i.val)) ∈ M.words ↔ _
    simp only [zero_add]
    rfl
  have hN : (fun x : ℤ → Fin 4 => (sites N (.r k)).restrict x) ⁻¹' E N k =
      (place (.r k) (cylinder N) : Set (ℤ → Fin 4)) := rfl
  have hd' : Disjoint (sites M (.r (0 : ℤ))) (sites N (.r k)) := hd
  have h := iIndepFun_infinitePi (P := fun _ : ℤ => p.toMeasure) (X := fun _ x => x)
    (fun _ => measurable_id)
  have hind := h.indepFun_finset _ _ hd' (fun i => measurable_pi_apply i)
  have hi := hind.measure_inter_preimage_eq_mul
    (E M 0) (E N k) (E M 0).toFinite.measurableSet (E N k).toFinite.measurableSet
  have hr : (sequenceLaw p).real ((cylinder M : Set (ℤ → Fin 4)) ∩ place (.r k) (cylinder N)) =
      (sequenceLaw p).real (cylinder M) * (sequenceLaw p).real (place (.r k) (cylinder N)) := by
    rw [← hM, ← hN]
    exact (congrArg ENNReal.toReal hi).trans (ENNReal.toReal_mul ..)
  have hu := measureReal_union_add_inter (μ := sequenceLaw p) (s := (cylinder M : Set _))
    (place (.r k) (cylinder N)).isOpen.measurableSet
  rw [cylinder_mass, rotate_mass p N k] at hr hu
  unfold alignedIndex
  rw [hr, eq_sub_of_add_eq hu, hr]

private theorem reflect_place (N : Model) (k : ℤ) : place (.sr k) (cylinder N) =
    place (.r (Int.sub (Int.sub 1 N.width) k)) (cylinder N.reverseComplement) := by
  apply Clopens.ext
  ext x
  change N.threshold ≤ score N.matrix (fun j => (x (-k - (j.val : ℤ))).rev) ↔
    N.threshold ≤ score (reverseComplement N.matrix)
      (fun j => x ((1 - (N.width : ℤ) - k) + (j.val : ℤ)))
  rw [score_reverseComplement]
  apply iff_of_eq
  apply congrArg (fun u => N.threshold ≤ score N.matrix u)
  funext j
  congr 2
  change -k - (j.val : ℤ) = 1 - (N.width : ℤ) - k + (↑(N.width - (j.val + 1)) : ℤ)
  have := j.isLt
  omega

private theorem disjoint_shift_of_bounds (M N : Model) (k : ℤ)
    (h : (M.width : ℤ) ≤ k ∨ k + N.width ≤ 0) : Disjoint (sites M 1) (sites N (.r k)) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz'
  change (0 : ℤ) + i.val = z at hi
  change k + (j.val : ℤ) = z at hj
  have := i.isLt
  have := j.isLt
  omega

private theorem candidate_represents (p : PMF (Fin 4)) (M N : Model) (g : DihedralGroup 0) :
    ∃ h ∈ candidates M N, alignedIndex p (cylinder M) (place h (cylinder N)) =
      alignedIndex p (cylinder M) (place g (cylinder N)) := by
  let K : ℤ := M.width + N.width
  have hK : K = (M.width : ℤ) + N.width := rfl
  have rot (k : ℤ) (hk : -K ≤ k ∧ k ≤ K) : DihedralGroup.r (n := 0) k ∈ candidates M N :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr hk, rfl⟩)
  have ref (k : ℤ) (hk : -K ≤ k ∧ k ≤ K) : DihedralGroup.sr (n := 0) k ∈ candidates M N :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr hk, rfl⟩)
  have same (U : Model) (i j : ℤ) (hi : (M.width : ℤ) ≤ i ∨ i + U.width ≤ 0)
      (hj : (M.width : ℤ) ≤ j ∨ j + U.width ≤ 0) :
      alignedIndex p (cylinder M) (place (.r i) (cylinder U)) =
        alignedIndex p (cylinder M) (place (.r j) (cylinder U)) :=
    (disjoint_shift_index p M U i (disjoint_shift_of_bounds M U i hi)).trans
      (disjoint_shift_index p M U j (disjoint_shift_of_bounds M U j hj)).symm
  cases g with
  | r k =>
    change ℤ at k
    by_cases hk : -K ≤ k ∧ k ≤ K
    · exact ⟨_, rot k hk, rfl⟩
    · exact ⟨_, rot K (by omega), same N K k (by omega) (by omega)⟩
  | sr k =>
    change ℤ at k
    by_cases hk : -K ≤ k ∧ k ≤ K
    · exact ⟨_, ref k hk, rfl⟩
    · refine ⟨_, ref (-K) (by omega), ?_⟩
      rw [reflect_place N (-K), reflect_place N k]
      apply same N.reverseComplement
      · left
        change (M.width : ℤ) ≤ 1 - (N.width : ℤ) - -K
        omega
      · change (M.width : ℤ) ≤ 1 - (N.width : ℤ) - k ∨ 1 - (N.width : ℤ) - k + N.width ≤ 0
        omega

/-- For any i.i.d. letter law, the supremum over all integer shifts and both orientations is
attained in the finite set `candidates`, taking zero similarity for a null union. No strand
symmetry or full support is needed (all-shifts version of Vorontsov et al.). -/
theorem bestIndex_attained (p : PMF (Fin 4)) (M N : Model) :
    ∃ g ∈ candidates M N, alignedIndex p (cylinder M) (place g (cylinder N)) =
      bestIndex p M N := by
  let J := fun g => alignedIndex p (cylinder M) (place g (cylinder N))
  obtain ⟨u, hu, _⟩ := candidate_represents p M N 1
  obtain ⟨g, hg, hmax⟩ := (candidates M N).exists_max_image J ⟨u, hu⟩
  have upper (k : DihedralGroup 0) : J k ≤ J g := by
    obtain ⟨h, hh, he⟩ := candidate_represents p M N k
    exact (show J h = J k from he) ▸ hmax h hh
  exact ⟨g, hg, (le_ciSup ⟨_, forall_mem_range.mpr upper⟩ g).antisymm (ciSup_le upper)⟩

private theorem ratio_bound (p : PMF (Fin 4)) (S T : Clopens (ℤ → Fin 4))
    (hs : 0 < (sequenceLaw p).real S) :
    alignedIndex p S T ≤ min ((sequenceLaw p).real S) ((sequenceLaw p).real T) /
      max ((sequenceLaw p).real S) ((sequenceLaw p).real T) := by
  apply div_le_div₀ (le_min measureReal_nonneg measureReal_nonneg)
    (le_min (measureReal_mono inter_subset_left) (measureReal_mono inter_subset_right))
    (hs.trans_le (le_max_left ..))
    (max_le (measureReal_mono subset_union_left) (measureReal_mono subset_union_right))

/-- Suppose the first model and the reverse complement of the second are nested at the origin,
with positive first mass. If the smaller-to-larger marginal mass ratio is at least as high on
the reverse strand as on the forward strand, that reverse-strand ratio is the all-shifts
similarity. No strand symmetry is assumed (Vorontsov et al., Jaccard index). -/
theorem bestIndex_of_nested_reverse (p : PMF (Fin 4)) (M N : Model)
    (hn : cylinder M ≤ cylinder N.reverseComplement ∨ cylinder N.reverseComplement ≤ cylinder M)
    (ha : 0 < thresholdPValue p M.matrix M.threshold) :
    let a := thresholdPValue p M.matrix M.threshold
    let b := thresholdPValue p N.matrix N.threshold
    let c := thresholdPValue p N.reverseComplement.matrix N.threshold
    min a b / max a b ≤ min a c / max a c → bestIndex p M N = min a c / max a c := by
  intro a b c hc
  have hs : 0 < (sequenceLaw p).real (cylinder M) := (cylinder_mass p M).symm ▸ ha
  have upper (g : DihedralGroup 0) :
      alignedIndex p (cylinder M) (place g (cylinder N)) ≤ min a c / max a c := by
    have h := ratio_bound p (cylinder M) (place g (cylinder N)) hs
    rw [cylinder_mass] at h
    cases g with
    | r k =>
      rw [rotate_mass p N k] at h
      exact h.trans hc
    | sr k =>
      have hr : (sequenceLaw p).real (place (.sr k) (cylinder N)) = c := by
        rw [reflect_place N k]
        exact rotate_mass p N.reverseComplement _
      rwa [hr] at h
  apply (ciSup_le upper).antisymm
  let g := DihedralGroup.sr (n := 0) (Int.sub 1 N.width)
  apply le_ciSup_of_le ⟨_, forall_mem_range.mpr upper⟩ g
  have hz : place g (cylinder N) = cylinder N.reverseComplement := by
    rw [reflect_place N (Int.sub 1 N.width),
      show Int.sub (Int.sub 1 N.width) (Int.sub 1 N.width) = 0 from sub_self _]
    apply Clopens.ext
    ext x
    change frame 1 x ∈ (cylinder N.reverseComplement : Set _) ↔ _
    rw [frame_one]
  rw [hz]
  change min a c / max a c ≤ (sequenceLaw p).real _ / (sequenceLaw p).real _
  have h₁ : (sequenceLaw p).real (cylinder M) = a := cylinder_mass p M
  have h₂ : (sequenceLaw p).real (cylinder N.reverseComplement) = c := cylinder_mass p _
  rcases hn with h | h
  · have hab : a ≤ c := h₁ ▸ h₂ ▸ measureReal_mono h
    rw [min_eq_left hab, max_eq_right hab, inter_eq_left.mpr h, union_eq_right.mpr h, h₁, h₂]
  · have hba : c ≤ a := h₁ ▸ h₂ ▸ measureReal_mono h
    rw [min_eq_right hba, max_eq_left hba, inter_eq_right.mpr h, union_eq_left.mpr h, h₁, h₂]

private def pairMatrix (a b c : Fin 4) (i : Fin 2) (d : Fin 4) : ℝ :=
  if i = 0 then (if d = a then 1 else 0) else (if d = b ∨ d = c then 1 else 0)

private theorem score_two (W : Fin 2 → Fin 4 → ℝ) (u : Fin 2 → Fin 4) :
    score W u = W 0 (u 0) + W 1 (u 1) := Fin.sum_univ_two _

private abbrev twoBase (a b c : Fin 4) : Model where
  width := 2
  matrix := pairMatrix a b c
  threshold := 2
  inhabited := ⟨![a, b], by rw [score_two]; norm_num [pairMatrix]⟩

private theorem twoBase_words (a b c : Fin 4) (u : Fin 2 → Fin 4) :
    2 ≤ score (twoBase a b c).matrix u ↔ u 0 = a ∧ (u 1 = b ∨ u 1 = c) := by
  rw [score_two]
  by_cases h : u 0 = a <;> by_cases h' : u 1 = b ∨ u 1 = c <;> norm_num [twoBase, pairMatrix, h, h']

private theorem twoBase_mem (a b c : Fin 4) (x : ℤ → Fin 4) :
    x ∈ cylinder (twoBase a b c) ↔ x 0 = a ∧ (x 1 = b ∨ x 1 = c) :=
  twoBase_words a b c (x ∘ origin 2)

private theorem twoBase_mem_rc (a b c : Fin 4) (x : ℤ → Fin 4) :
    x ∈ cylinder (twoBase a b c).reverseComplement ↔
      (x 1).rev = a ∧ ((x 0).rev = b ∨ (x 0).rev = c) := by
  change 2 ≤ score (reverseComplement (twoBase a b c).matrix) (x ∘ origin 2) ↔ _
  rw [score_reverseComplement, twoBase_words]
  rfl

private theorem twoColumn_tail (p : PMF (Fin 4)) (W : Fin 2 → Fin 4 → ℝ) (t : ℝ) :
    thresholdPValue p W t = ∑ a : Fin 4, ∑ b : Fin 4,
      if t ≤ W 0 a + W 1 b then (p a).toReal * (p b).toReal else 0 := by
  classical
  let e : Fin 4 × Fin 4 ≃ (Fin 2 → Fin 4) :=
    { toFun := fun q => ![q.1, q.2]
      invFun := fun u => (u 0, u 1)
      left_inv := fun _ => rfl
      right_inv := fun u => by funext j; fin_cases j <;> rfl }
  have he : {u | t ≤ score W u}.toFinite.toFinset = Finset.univ.filter (fun u => t ≤ score W u) :=
    Finset.ext fun _ => by simp
  rw [thresholdPValue, wordMass, he, Finset.sum_filter, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [score_two, bgLik, Fin.prod_univ_two]
  rfl

private def skew : PMF (Fin 4) := PMF.ofFintype
  (fun a => ENNReal.ofReal (if a = 0 then 7 / 10 else 1 / 10)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => by split_ifs <;> norm_num)]
    norm_num [Fin.sum_univ_four])

/-- With A of probability `7/10` and C,G,T each of probability `1/10`, the models accepting
AA or AC, and TT, have all-shifts distances `1/8` and `1/2` in opposite orders. This is the
strand-asymmetry counterexample to the unqualified metric claim of Vorontsov et al. -/
theorem strand_asymmetry_example : ∃ (p : PMF (Fin 4)) (M N : Model),
    (∀ a, (p a).toReal = if a = 0 then 7 / 10 else 1 / 10) ∧
    (∀ x : ℤ → Fin 4, x ∈ cylinder M ↔ x 0 = 0 ∧ (x 1 = 0 ∨ x 1 = 1)) ∧
    (∀ x : ℤ → Fin 4, x ∈ cylinder N ↔ x 0 = 3 ∧ x 1 = 3) ∧
    1 - bestIndex p M N = 1 / 8 ∧ 1 - bestIndex p N M = 1 / 2 := by
  let M := twoBase 0 0 1
  let N := twoBase 3 3 3
  have hsk (a : Fin 4) : (skew a).toReal = if a = 0 then 7 / 10 else 1 / 10 := by
    by_cases h : a = 0 <;> norm_num [skew, PMF.ofFintype_apply, h]
  have hMN : cylinder N.reverseComplement ≤ cylinder M := by
    intro x hx
    obtain ⟨ha, hb⟩ := (twoBase_mem_rc 3 3 3 x).mp hx
    apply (twoBase_mem 0 0 1 x).mpr
    exact ⟨Fin.rev_involutive.eq_iff.mp (or_self_iff.mp hb),
      Or.inl (Fin.rev_involutive.eq_iff.mp ha)⟩
  have hNM : cylinder N ≤ cylinder M.reverseComplement := by
    intro x hx
    obtain ⟨ha, hb⟩ := (twoBase_mem 3 3 3 x).mp hx
    apply (twoBase_mem_rc 0 0 1 x).mpr
    rw [ha, or_self_iff.mp hb]
    exact ⟨rfl, Or.inl rfl⟩
  have hm : thresholdPValue skew M.matrix M.threshold = 56 / 100 := by
    rw [twoColumn_tail skew M.matrix]
    norm_num [M, twoBase, pairMatrix, Fin.sum_univ_four, hsk]
  have hn : thresholdPValue skew N.matrix N.threshold = 1 / 100 := by
    rw [twoColumn_tail skew N.matrix]
    norm_num [N, twoBase, pairMatrix, Fin.sum_univ_four, hsk]
  have hrm : thresholdPValue skew M.reverseComplement.matrix M.threshold = 2 / 100 := by
    change thresholdPValue skew (reverseComplement (pairMatrix 0 0 1)) 2 = _
    rw [twoColumn_tail]
    norm_num [reverseComplement, Cslib.Bioinformatics.Regulatory.ConvolutionPWM.rcFilter,
      pairMatrix, Fin.sum_univ_four, hsk, Fin.rev]
  have hrn : thresholdPValue skew N.reverseComplement.matrix N.threshold = 49 / 100 := by
    change thresholdPValue skew (reverseComplement (pairMatrix 3 3 3)) 2 = _
    rw [twoColumn_tail]
    norm_num [reverseComplement, Cslib.Bioinformatics.Regulatory.ConvolutionPWM.rcFilter,
      pairMatrix, Fin.sum_univ_four, hsk, Fin.rev]
  refine ⟨skew, M, N, hsk, twoBase_mem 0 0 1, fun x => ?_, ?_, ?_⟩
  · simpa only [or_self] using twoBase_mem 3 3 3 x
  · have h := bestIndex_of_nested_reverse skew M N (.inr hMN) (by rw [hm]; norm_num)
    dsimp only at h
    rw [hm, hn, hrn] at h
    rw [h (by norm_num)]
    norm_num
  · have h := bestIndex_of_nested_reverse skew N M (.inl hNM) (by rw [hn]; norm_num)
    dsimp only at h
    rw [hn, hm, hrm] at h
    rw [h (by norm_num)]
    norm_num

end Domains.Biology.Bioinformatics.PWMJaccardMetric
