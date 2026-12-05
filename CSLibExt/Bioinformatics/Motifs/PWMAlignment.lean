/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Regulatory.ConvolutionPWM
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import MathlibExt.Combinatorics.JaccardEvent

/-!
# Thresholded position weight matrices on a common sequence space

Letters are indexed by `Fin 4` in the order A,C,G,T, so `Fin.rev` interchanges the
complementary pairs. Finite words are sampled from the same two-sided i.i.d. sequence,
allowing aligned models of different widths to be compared in a single sample space.
Zero-padding preserves score-event probabilities for any i.i.d. letter law. Reverse complementation
preserves the score distribution when complementary letters have equal probability.

Source: Vorontsov, Kulakovskiy and Makeev, *Jaccard index based similarity measure to compare
transcription factor binding site models* (2013), Appendix, doi:10.1186/1748-7188-8-23.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Measure ProbabilityTheory

namespace Cslib.Bioinformatics.Motifs.PWM
namespace Alignment

/-- A stationary independent background with positive mass on every letter and equal masses
on the two members of each complementary pair. -/
structure Background where
  law : PMF (Fin 4)
  positive : ∀ a, law a ≠ 0
  strand : ∀ a, law a.rev = law a

/-- The stationary i.i.d. sequence indexed by all integer positions. -/
def Background.sequence (B : Background) : Measure (ℤ → Fin 4) :=
  infinitePi fun _ => B.law.toMeasure

instance (B : Background) : IsProbabilityMeasure B.sequence :=
  inferInstanceAs (IsProbabilityMeasure (infinitePi _))

instance (B : Background) : B.sequence.IsOpenPosMeasure where
  open_pos s hs := by
    rintro ⟨x, hx⟩
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hs x hx
    apply ne_of_gt
    apply lt_of_lt_of_le _ (measure_mono hsub)
    rw [Background.sequence, infinitePi_pi _ (fun i hi => (hu i hi).1.measurableSet)]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have h := measure_mono (singleton_subset_iff.mpr (hu i hi).2) (μ := B.law.toMeasure)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h
    exact ((pos_iff_ne_zero.mpr (B.positive _)).trans_le h).ne'

/-- Probability of a finite word set, summing the canonical product background likelihoods. -/
def wordMass {w : ℕ} (p : PMF (Fin 4)) (s : Set (Fin w → Fin 4)) : ℝ :=
  ∑ u ∈ s.toFinite.toFinset, bgLik (fun a => (p a).toReal) u

/-- Any injectively indexed window of the sequence has the finite product word law. -/
theorem window_mass {w : ℕ} (p : PMF (Fin 4)) (i : Fin w ↪ ℤ) (s : Set (Fin w → Fin 4)) :
    (infinitePi fun _ : ℤ => p.toMeasure).real ((fun x j => x (i j)) ⁻¹' s) = wordMass p s := by
  classical
  have hm : Measurable (fun (x : ℤ → Fin 4) j => x (i j)) := by fun_prop
  rw [← map_measureReal_apply hm s.toFinite.measurableSet,
    map_infinitePi_infinitePi_of_inj i.injective, infinitePi_eq_pi]
  let ν : Measure (Fin w → Fin 4) := Measure.pi fun _ => p.toMeasure
  change ν.real s = _
  rw [← s.toFinite.coe_toFinset, ← sum_measureReal_singleton]
  unfold wordMass
  simp only [Finset.finite_toSet_toFinset]
  apply Finset.sum_congr rfl
  intro x _
  simp [ν, measureReal_def, Measure.pi_singleton, bgLik]

/-- Read the sequence in a shifted frame. A reflection complements the letters as well as
reversing the coordinates. In `.sr k`, position `j` reads original position `-k-j`. -/
def frame : DihedralGroup 0 → (ℤ → Fin 4) → ℤ → Fin 4
  | .r k, x, j => x (Int.add k j)
  | .sr k, x, j => (x (Int.sub (Int.neg k) j)).rev

@[simp] theorem frame_one (x : ℤ → Fin 4) : frame 1 x = x := by
  funext j
  change x ((0 : ℤ) + j) = _
  rw [zero_add]

theorem frame_mul (g h : DihedralGroup 0) (x : ℤ → Fin 4) :
    frame (g * h) x = frame h (frame g x) := by
  cases g with | r i | sr i =>
    cases h with | r j | sr j =>
      change ℤ at i j
      funext z
      first
      | change x ((i + j) + z) = x (i + (j + z)); rw [add_assoc]
      | change (x (-(j - i) - z)).rev = (x (i + (-j - z))).rev; congr 2; omega
      | change (x (-(i + j) - z)).rev = (x (-i - (j + z))).rev; congr 2; omega
      | change x ((j - i) + z) = (x (-i - (-j - z))).rev.rev; rw [Fin.rev_rev]; congr 1; omega

private theorem continuous_frame (g : DihedralGroup 0) : Continuous (frame g) := by
  cases g with
  | r k => exact continuous_pi fun j => continuous_apply _
  | sr k =>
    exact continuous_pi fun j => (continuous_of_discreteTopology (f := Fin.rev)).comp
      (continuous_apply _)

private theorem map_complement (p : PMF (Fin 4)) (hs : ∀ a, p a.rev = p a) :
    p.toMeasure.map Fin.rev = p.toMeasure := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have h : Fin.rev ⁻¹' {a} = {a.rev} := by ext b; exact Fin.rev_involutive.eq_iff
  rw [h, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hs]

/-- If `p a.rev = p a` for every letter `a`, every shift and reverse-complement frame preserves
the two-sided i.i.d. law with letter distribution `p`. Zero-probability letters are allowed. -/
theorem frame_preserving_law (p : PMF (Fin 4)) (hs : ∀ a, p a.rev = p a) (g : DihedralGroup 0) :
    MeasurePreserving (frame g) (infinitePi fun _ : ℤ => p.toMeasure)
      (infinitePi fun _ : ℤ => p.toMeasure) := by
  refine ⟨(continuous_frame g).measurable, ?_⟩
  cases g with
  | r k =>
    exact map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => p.toMeasure)
      (f := fun j => Int.add k j) (fun _ _ h => add_left_cancel h)
  | sr k =>
    change ℤ at k
    let read := fun (x : ℤ → Fin 4) (j : ℤ) => x (Int.sub (Int.neg k) j)
    have hm : Measurable read := by fun_prop [read]
    change (infinitePi fun _ : ℤ => p.toMeasure).map
      ((fun (x : ℤ → Fin 4) j => (x j).rev) ∘ read) = _
    have hc : Measurable (fun (x : ℤ → Fin 4) (j : ℤ) => (x j).rev) :=
      Measurable.of_eval fun j => (measurable_of_finite Fin.rev).comp (measurable_pi_apply j)
    rw [← Measure.map_map hc hm]
    rw [show (infinitePi fun _ : ℤ => p.toMeasure).map read = infinitePi (fun _ : ℤ => p.toMeasure)
      from map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ => p.toMeasure) (f := fun j => Int.sub (Int.neg k) j) (by
        intro i j h
        change -k - i = -k - j at h
        exact sub_right_inj.mp h)]
    rw [infinitePi_map_pi _ (fun _ => measurable_of_finite Fin.rev)]
    simp_rw [map_complement p hs]

/-- Every alignment preserves the two-sided i.i.d. background of the word-set metric: its
letter law has full support and gives equal probability to complementary letters. -/
theorem frame_preserving (B : Background) (g : DihedralGroup 0) :
    MeasurePreserving (frame g) B.sequence B.sequence := frame_preserving_law B.law B.strand g

/-- Reframe a nonempty clopen event by pulling it back along the sequence transformation. -/
def reframe {B : Background} (g : DihedralGroup 0) (s : JaccardLattice.Event B.sequence) :
    JaccardLattice.Event B.sequence :=
  ⟨⟨frame g ⁻¹' s.carrier, by exact s.val.isClopen.preimage (continuous_frame g)⟩, by
    obtain ⟨x, hx⟩ := s.property
    refine ⟨frame g⁻¹ x, ?_⟩
    change frame g (frame g⁻¹ x) ∈ s.carrier
    rwa [← frame_mul, inv_mul_cancel, frame_one]⟩

private theorem reframe_one {B : Background} (s : JaccardLattice.Event B.sequence) :
    reframe 1 s = s := by
  apply Subtype.ext
  apply TopologicalSpace.Clopens.ext
  ext x
  change frame 1 x ∈ s.carrier ↔ _
  rw [frame_one]
  rfl

private theorem reframe_mul {B : Background} (g h : DihedralGroup 0)
    (s : JaccardLattice.Event B.sequence) : reframe (g * h) s = reframe g (reframe h s) := by
  apply Subtype.ext
  apply TopologicalSpace.Clopens.ext
  ext x
  change frame (g * h) x ∈ s.carrier ↔ frame h (frame g x) ∈ s.carrier
  rw [frame_mul]

private theorem mass_preimage (B : Background) (g : DihedralGroup 0)
    {s : Set (ℤ → Fin 4)} (hs : MeasurableSet s) :
    B.sequence.real (frame g ⁻¹' s) = B.sequence.real s := by
  rw [← map_measureReal_apply (frame_preserving B g).measurable hs, (frame_preserving B g).map_eq]

/-- Under a full-support, complement-symmetric i.i.d. law, shifts and reverse complements
act by isometries of the fixed-alignment Jaccard metric on nonempty clopen events. -/
def alignment (B : Background) : DihedralGroup 0 →*
    (JaccardLattice.Event B.sequence ≃ᵢ JaccardLattice.Event B.sequence) where
  toFun g := {
    toFun := reframe g
    invFun := reframe g⁻¹
    left_inv := fun s => by rw [← reframe_mul, inv_mul_cancel, reframe_one]
    right_inv := fun s => by rw [← reframe_mul, mul_inv_cancel, reframe_one]
    isometry_toFun := Isometry.of_dist_eq fun s t => by
      simp only [JaccardLattice.Event.dist_eq]
      change 1 - B.sequence.real (frame g ⁻¹' (s.carrier ∩ t.carrier)) /
        B.sequence.real (frame g ⁻¹' (s.carrier ∪ t.carrier)) = _
      rw [mass_preimage B g (s := s.carrier ∩ t.carrier)
        (s.val.isOpen.inter t.val.isOpen).measurableSet, mass_preimage B g
        (s := s.carrier ∪ t.carrier) (s.val.isOpen.union t.val.isOpen).measurableSet] }
  map_one' := by apply IsometryEquiv.ext; exact reframe_one
  map_mul' g h := by apply IsometryEquiv.ext; exact reframe_mul g h

/-- A PWM paired with its own real threshold. The accepted word set must be nonempty;
no equality of thresholds or tail probabilities is required between two models. -/
structure Model where
  width : ℕ
  matrix : Fin width → Fin 4 → ℝ
  threshold : ℝ
  inhabited : ∃ x, threshold ≤ score matrix x

/-- Exactly the finite words passing the threshold (equality passes). -/
def Model.words (M : Model) : Set (Fin M.width → Fin 4) := {u | M.threshold ≤ score M.matrix u}

/-- Window at origin zero. -/
def origin (w : ℕ) : Fin w ↪ ℤ := ⟨fun i => i.val, by
  intro i j h
  exact Fin.ext (Int.ofNat_inj.mp h)⟩

/-- The cylinder determined by the threshold word set at the origin. -/
def Model.event (B : Background) (M : Model) : JaccardLattice.Event B.sequence := by
  let read := fun (x : ℤ → Fin 4) j => x (origin M.width j)
  refine ⟨⟨read ⁻¹' M.words, (isClopen_discrete _).preimage
    (continuous_pi fun _ => continuous_apply _)⟩, ?_⟩
  obtain ⟨u, hu⟩ := M.inhabited
  obtain ⟨x, hx⟩ := (origin M.width).injective.surjective_comp_right (γ := Fin 4) u
  change x ∘ origin M.width = u at hx
  exact ⟨x, by change M.threshold ≤ score M.matrix (x ∘ origin M.width); rwa [hx]⟩

/-- The event probability is the direct sum of the background likelihoods of passing words. -/
theorem Model.event_mass (B : Background) (M : Model) :
    B.sequence.real (M.event B).carrier = wordMass B.law M.words :=
  window_mass B.law (origin M.width) M.words

/-- Insert zeros on both sides, leaving `w` original columns after the first `l` zeros. -/
def pad {w : ℕ} (l r : ℕ) (W : Fin w → Fin 4 → ℝ) : Fin (l + (w + r)) → Fin 4 → ℝ :=
  Fin.append (fun _ => 0) (Fin.append W (fun _ => 0))

/-- Inclusion of the original word positions in a padded window. -/
def inner {w : ℕ} (l r : ℕ) (j : Fin w) : Fin (l + (w + r)) := (j.castAdd r).natAdd l

theorem score_pad {w : ℕ} (l r : ℕ) (W : Fin w → Fin 4 → ℝ) (x : Fin (l + (w + r)) → Fin 4) :
    score (pad l r W) x = score W (x ∘ inner l r) := by
  unfold score pad
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp [inner]

/-- Reverse the order of columns and exchange each letter with its complement. -/
def reverseComplement {w : ℕ} (W : Fin w → Fin 4 → ℝ) : Fin w → Fin 4 → ℝ :=
  Regulatory.ConvolutionPWM.rcFilter Fin.rev W

theorem score_reverseComplement {w : ℕ} (W : Fin w → Fin 4 → ℝ) (x : Fin w → Fin 4) :
    score (reverseComplement W) x = score W (fun j => (x j.rev).rev) := by
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  simp [reverseComplement, Regulatory.ConvolutionPWM.rcFilter, Fin.revPerm]

/-- Restricting a padded word to its inner columns preserves the mass of any word event
under any i.i.d. letter law. -/
theorem wordMass_preimage_inner {w : ℕ} (p : PMF (Fin 4)) (l r : ℕ) (s : Set (Fin w → Fin 4)) :
    wordMass p ((fun x => x ∘ inner l r) ⁻¹' s) = wordMass p s := by
  let pos : Fin w ↪ ℤ := ⟨fun i => (l : ℤ) + i.val, by
    intro i j h; exact Fin.ext (Int.ofNat_inj.mp (add_left_cancel h))⟩
  rw [← window_mass p (origin (l + (w + r))), ← window_mass p pos]
  congr 1

/-- Zero-padding preserves every score event, including exact-score fibers and threshold tails.
This requires only an i.i.d. probability law, not strand symmetry or full support. -/
theorem wordMass_pad {w : ℕ} (p : PMF (Fin 4)) (l r : ℕ) (W : Fin w → Fin 4 → ℝ) (s : Set ℝ) :
    wordMass p {x | score (pad l r W) x ∈ s} = wordMass p {x | score W x ∈ s} := by
  simp only [score_pad]
  exact wordMass_preimage_inner p l r {u | score W u ∈ s}


/-- For any i.i.d. letter law, common zero-padding preserves both the probability of passing
both thresholds and that of passing at least one. No support or strand assumption is needed. -/
theorem wordMass_pad_inter_union {w : ℕ} (p : PMF (Fin 4)) (l r : ℕ)
    (U V : Fin w → Fin 4 → ℝ) (a b : ℝ) :
    let S := {u | a ≤ score U u}
    let T := {u | b ≤ score V u}
    let S' := {u | a ≤ score (pad l r U) u}
    let T' := {u | b ≤ score (pad l r V) u}
    wordMass p (S' ∩ T') = wordMass p (S ∩ T) ∧ wordMass p (S' ∪ T') = wordMass p (S ∪ T) := by
  intro S T S' T'
  have hU : S' = (fun x => x ∘ inner l r) ⁻¹' S := by
    ext x
    change a ≤ _ ↔ a ≤ _
    rw [score_pad]
  have hV : T' = (fun x => x ∘ inner l r) ⁻¹' T := by
    ext x
    change b ≤ _ ↔ b ≤ _
    rw [score_pad]
  rw [hU, hV, ← preimage_inter, ← preimage_union, wordMass_preimage_inner, wordMass_preimage_inner]
  exact ⟨rfl, rfl⟩

/-- For any i.i.d. background with positive union mass, common zero-padding preserves that
positivity and the conditional Jaccard ratio (Lemma 3, proved in the Appendix). -/
theorem jaccardRatio_pad {w : ℕ} (p : PMF (Fin 4)) (l r : ℕ)
    (U V : Fin w → Fin 4 → ℝ) (a b : ℝ) :
    let S := {u | a ≤ score U u}
    let T := {u | b ≤ score V u}
    let S' := {u | a ≤ score (pad l r U) u}
    let T' := {u | b ≤ score (pad l r V) u}
    0 < wordMass p (S ∪ T) → 0 < wordMass p (S' ∪ T') ∧
      wordMass p (S' ∩ T') / wordMass p (S' ∪ T') = wordMass p (S ∩ T) / wordMass p (S ∪ T) := by
  intro S T S' T' h
  obtain ⟨hi, hu⟩ := wordMass_pad_inter_union p l r U V a b
  exact ⟨hu.symm ▸ h, congrArg₂ (· / ·) hi hu⟩

private theorem rc_score_eq {w : ℕ} (W : Fin w → Fin 4 → ℝ) (x : ℤ → Fin 4) :
    score (reverseComplement W) (x ∘ origin w) =
      score W (frame (.sr (Int.sub 1 w)) x ∘ origin w) := by
  rw [score_reverseComplement]
  congr 1
  funext i
  change (x (↑(w - (i.val + 1)) : ℤ)).rev = (x (-(1 - (w : ℤ)) - i.val)).rev
  congr 2
  omega

/-- Under an i.i.d. law giving equal probabilities to complementary letters, reverse
complementation preserves the probability of every score fiber and threshold tail. Letters of
zero probability are allowed. -/
theorem wordMass_reverseComplement {w : ℕ} (p : PMF (Fin 4)) (hs : ∀ a, p a.rev = p a)
    (W : Fin w → Fin 4 → ℝ) (s : Set ℝ) :
    wordMass p {x | score (reverseComplement W) x ∈ s} =
      wordMass p {x | score W x ∈ s} := by
  rw [← window_mass p (origin w), ← window_mass p (origin w)]
  let h := DihedralGroup.sr (n := 0) (Int.sub 1 w)
  let E := (fun (x : ℤ → Fin 4) j => x (origin w j)) ⁻¹' {u | score W u ∈ s}
  have hm : MeasurableSet E :=
    ({u | score W u ∈ s} : Set (Fin w → Fin 4)).toFinite.measurableSet.preimage (by fun_prop)
  let μ := infinitePi fun _ : ℤ => p.toMeasure
  change μ.real _ = μ.real E
  have hp := frame_preserving_law p hs h
  have hh : μ.real (frame h ⁻¹' E) = μ.real E := by
    rw [← map_measureReal_apply hp.measurable hm, hp.map_eq]
  rw [← hh]
  congr 1
  ext x
  change score (reverseComplement W) (x ∘ origin w) ∈ s ↔ score W (frame h x ∘ origin w) ∈ s
  rw [rc_score_eq]

/-- The padded threshold pair, on the larger window. -/
def Model.pad (M : Model) (l r : ℕ) : Model where
  width := l + (M.width + r)
  matrix := Alignment.pad l r M.matrix
  threshold := M.threshold
  inhabited := by
    obtain ⟨u, hu⟩ := M.inhabited
    refine ⟨Fin.append (fun _ => 0) (Fin.append u (fun _ => 0)), ?_⟩
    simpa [score_pad, Function.comp_def, inner] using hu

/-- In the common sequence space, inserting `l` leading zeros translates the original event
by `l`; trailing zeros need no translation. -/
theorem Model.event_pad (B : Background) (M : Model) (l r : ℕ) :
    ((M.pad l r).event B) = alignment B (.r (l : ℤ)) (M.event B) := by
  apply Subtype.ext
  apply TopologicalSpace.Clopens.ext
  ext x
  change M.threshold ≤ score (Alignment.pad l r M.matrix) (x ∘ origin (l + (M.width + r))) ↔
    M.threshold ≤ score M.matrix (frame (.r (l : ℤ)) x ∘ origin M.width)
  rw [score_pad]
  apply iff_of_eq
  apply congrArg (fun u => M.threshold ≤ score M.matrix u)
  funext i
  change x (↑(l + i.val) : ℤ) = x ((l : ℤ) + i.val)
  rw [Nat.cast_add]

/-- For nonempty threshold models under a full-support, strand-symmetric i.i.d. law, common
zero-padding leaves their fixed-alignment Jaccard distance unchanged (Lemma 3, proved in the
Appendix). -/
theorem dist_event_pad (B : Background) (M N : Model) (l r : ℕ) :
    dist ((M.pad l r).event B) ((N.pad l r).event B) = dist (M.event B) (N.event B) := by
  rw [Model.event_pad, Model.event_pad, IsometryEquiv.dist_eq]

/-- The reverse-complement PWM with the original threshold. -/
def Model.reverseComplement (M : Model) : Model where
  width := M.width
  matrix := Alignment.reverseComplement M.matrix
  threshold := M.threshold
  inhabited := by
    obtain ⟨u, hu⟩ := M.inhabited
    refine ⟨fun i => (u i.rev).rev, ?_⟩
    simpa only [score_reverseComplement, Fin.rev_rev] using hu

/-- Reading the window backwards and complementing each letter realizes the reverse-complement
matrix on threshold events: column `j` reads position `w - 1 - j`, a reflection about the
window center. At width zero there are no positions to read. -/
theorem Model.event_reverseComplement (B : Background) (M : Model) :
    M.reverseComplement.event B = alignment B (.sr (Int.sub 1 M.width)) (M.event B) := by
  apply Subtype.ext
  apply TopologicalSpace.Clopens.ext
  ext x
  change M.threshold ≤ score (Alignment.reverseComplement M.matrix) (x ∘ origin M.width) ↔
    M.threshold ≤ score M.matrix (frame (.sr (Int.sub 1 M.width)) x ∘ origin M.width)
  rw [rc_score_eq]

/-- For two nonempty threshold sets in a common window without a shift, the fixed distance
is one minus the background mass of their intersection divided by that of their union. The
full-support i.i.d. background makes the denominator positive. -/
theorem dist_same_window (B : Background) {w : ℕ} (U V : Fin w → Fin 4 → ℝ) (a b : ℝ)
    (hu : ∃ u, a ≤ score U u) (hv : ∃ v, b ≤ score V v) :
    let M : Model := ⟨w, U, a, hu⟩
    let N : Model := ⟨w, V, b, hv⟩
    dist (M.event B) (N.event B) =
      1 - wordMass B.law (M.words ∩ N.words) / wordMass B.law (M.words ∪ N.words) := by
  intro M N
  rw [JaccardLattice.Event.dist_eq, ← window_mass B.law (origin w) (M.words ∩ N.words),
    ← window_mass B.law (origin w) (M.words ∪ N.words)]
  rfl

/-- Equal letter probabilities give a common weight to every word in the window. -/
theorem wordMass_uniform {w : ℕ} (p : PMF (Fin 4)) {c : ℝ} (hc : ∀ a, (p a).toReal = c)
    (s : Set (Fin w → Fin 4)) : wordMass p s = s.toFinite.toFinset.card * c ^ w := by
  simp [wordMass, bgLik, hc]

/-- For two nonempty threshold sets of the same width, in a common window without a shift,
a uniform i.i.d. background gives the ordinary cardinality Jaccard distance. -/
theorem dist_uniform (B : Background) {c : ℝ} (hc : ∀ a, (B.law a).toReal = c)
    {w : ℕ} (U V : Fin w → Fin 4 → ℝ) (a b : ℝ)
    (hu : ∃ u, a ≤ score U u) (hv : ∃ v, b ≤ score V v) :
    let M : Model := ⟨w, U, a, hu⟩
    let N : Model := ⟨w, V, b, hv⟩
    dist (M.event B) (N.event B) = 1 - ((M.words ∩ N.words).toFinite.toFinset.card : ℝ) /
      (M.words ∪ N.words).toFinite.toFinset.card := by
  intro M N
  have hn : c ≠ 0 := by
    rw [← hc 0]
    exact (ENNReal.toReal_pos (B.positive 0) (B.law.apply_ne_top 0)).ne'
  rw [dist_same_window B U V a b hu hv, wordMass_uniform B.law hc, wordMass_uniform B.law hc,
    mul_div_mul_right _ _ (pow_ne_zero _ hn)]

/-- For integral matrices and thresholds, the finite-word mass agrees with the existing
column-convolution P-value. -/
theorem wordMass_int_tail {w : ℕ} (p : PMF (Fin 4)) (W : Fin w → Fin 4 → ℤ) (t : ℤ) :
    wordMass p {u | (t : ℝ) ≤ score (fun i a => (W i a : ℝ)) u} =
      pValue (fun a => (p a).toReal) W t := by
  classical
  rw [pValue_eq, wordMass]
  congr 1
  apply Finset.ext
  intro u
  rw [Finset.mem_filter]
  simp [score, ← Int.cast_sum]

/-- The same agreement with the canonical score distribution holds on each integral score fiber. -/
theorem wordMass_int_fiber {w : ℕ} (p : PMF (Fin 4)) (W : Fin w → Fin 4 → ℤ) (s : ℤ) :
    wordMass p {u | score (fun i a => (W i a : ℝ)) u = (s : ℝ)} =
      scoreDist (fun a => (p a).toReal) W s := by
  classical
  rw [scoreDist_apply, wordMass]
  congr 1
  apply Finset.ext
  intro u
  rw [Finset.mem_filter]
  simp [score, ← Int.cast_sum]

end Alignment
end Cslib.Bioinformatics.Motifs.PWM
