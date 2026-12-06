/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Motifs.PWMAlignment
public import MathlibExt.Topology.MetricSpace.OrbitDistance

/-!
# All-shifts Jaccard distance between thresholded position weight matrices

Vorontsov, Kulakovskiy and Makeev (2013), doi:10.1186/1748-7188-8-23, Appendix.
The relative alignment induced by composing two optimal alignments need not overlap.
For nonempty threshold word sets under a full-support, complement-symmetric i.i.d. background,
we therefore optimize over every integer shift and both orientations, not just overlapping shifts.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Measure ProbabilityTheory JaccardLattice IsometryEquiv

namespace Cslib.Bioinformatics.Motifs.PWM.Alignment

/-- Coordinate on the original sequence read at an index in an aligned frame. -/
def position (g : DihedralGroup 0) : ℤ → ℤ :=
  match g with
  | .r k => Int.add k
  | .sr k => Int.sub (Int.neg k)

private def letter (g : DihedralGroup 0) : Fin 4 → Fin 4 :=
  match g with
  | .r _ => id
  | .sr _ => Fin.rev

private theorem frame_eq (g : DihedralGroup 0) (x : ℤ → Fin 4) (i : ℤ) :
    frame g x i = letter g (x (position g i)) := by cases g <;> rfl

/-- Sequence coordinates read by a model in a given alignment. -/
def sites (M : Model) (g : DihedralGroup 0) : Finset ℤ :=
  Finset.univ.image fun j : Fin M.width => position g j.val

private def localWords (M : Model) (g : DihedralGroup 0) : Set (sites M g → Fin 4) :=
  {u | (fun j : Fin M.width => letter g (u ⟨position g j.val,
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)) ∈ M.words}

private theorem carrier_eq (B : Background) (M : Model) (g : DihedralGroup 0) :
    (alignment B g (M.event B)).carrier = (sites M g).restrict ⁻¹' localWords M g := by
  ext x
  change (fun j : Fin M.width => frame g x j.val) ∈ M.words ↔ _
  simp only [frame_eq]
  rfl

private theorem aligned_mass (B : Background) (M : Model) (g : DihedralGroup 0) :
    B.sequence.real (alignment B g (M.event B)).carrier = wordMass B.law M.words := by
  change B.sequence.real (frame g ⁻¹' (M.event B).carrier) = _
  rw [← map_measureReal_apply (s := (M.event B).carrier) (frame_preserving B g).measurable
    (M.event B).val.isOpen.measurableSet,
    (frame_preserving B g).map_eq, Model.event_mass]

/-- For disjoint windows under an i.i.d. background, the intersection mass factors. Strand
symmetry ensures that the factors are the original PWM tail probabilities even after reflection. -/
theorem disjoint_inter_mass (B : Background) (M N : Model) (g h : DihedralGroup 0)
    (hd : Disjoint (sites M g) (sites N h)) :
    B.sequence.real ((alignment B g (M.event B)).carrier ∩ (alignment B h (N.event B)).carrier) =
      wordMass B.law M.words * wordMass B.law N.words := by
  have hi := iIndepFun_infinitePi (P := fun _ : ℤ => B.law.toMeasure)
    (X := fun _ x => x) (fun _ => measurable_id)
  have hp := hi.indepFun_finset _ _ hd (fun i => measurable_pi_apply i)
  have he := hp.measure_inter_preimage_eq_mul (localWords M g) (localWords N h)
    (localWords M g).toFinite.measurableSet (localWords N h).toFinite.measurableSet
  rw [← aligned_mass B M g, ← aligned_mass B N h, carrier_eq, carrier_eq]
  exact (congrArg ENNReal.toReal he).trans (ENNReal.toReal_mul ..)

/-- For disjoint windows of nonempty models under a full-support, strand-symmetric i.i.d.
background, fixed distance is `1 - pq / (p + q - pq)` for the two marginal tail probabilities. -/
theorem disjoint_distance (B : Background) (M N : Model) (g : DihedralGroup 0)
    (hd : Disjoint (sites M 1) (sites N g)) :
    dist (M.event B) (alignment B g (N.event B)) =
      let p := wordMass B.law M.words
      let q := wordMass B.law N.words
      1 - p * q / (p + q - p * q) := by
  let s := M.event B
  let t := alignment B g (N.event B)
  have hi : B.sequence.real (s.carrier ∩ t.carrier) =
      wordMass B.law M.words * wordMass B.law N.words := by
    simpa only [map_one, coe_one, id_eq] using disjoint_inter_mass B M N 1 g hd
  have hu := measureReal_union_add_inter (μ := B.sequence) (s := s.carrier)
    (t := t.carrier) t.val.isOpen.measurableSet
  rw [hi, show B.sequence.real s.carrier = _ from M.event_mass B,
    show B.sequence.real t.carrier = _ from aligned_mass B N g] at hu
  change 1 - B.sequence.real (s.carrier ∩ t.carrier) / B.sequence.real (s.carrier ∪ t.carrier) = _
  rw [hi, eq_sub_of_add_eq hu]

/-- Both orientations at offsets between minus and plus the sum of the widths. -/
def candidates (M N : Model) : Finset (DihedralGroup 0) :=
  let k : ℤ := M.width + N.width
  let s := Finset.Icc (-k) k
  s.image (fun j : ℤ => DihedralGroup.r (n := 0) j) ∪
    s.image (fun j : ℤ => DihedralGroup.sr (n := 0) j)

private theorem disjoint_of_outside (M N : Model) (g : DihedralGroup 0) (hg : g ∉ candidates M N) :
    Disjoint (sites M 1) (sites N g) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz'
  change (0 : ℤ) + i.val = z at hi
  rw [zero_add] at hi
  apply hg
  have h₁ := i.isLt
  have h₂ := j.isLt
  cases g with
  | r k =>
    change ℤ at k
    change k + (j.val : ℤ) = z at hj
    apply Finset.mem_union_left _
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr (by constructor <;> omega), rfl⟩
  | sr k =>
    change ℤ at k
    change -k - (j.val : ℤ) = z at hj
    apply Finset.mem_union_right _
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr (by constructor <;> omega), rfl⟩

/-- There are finitely many attained values even though all integer shifts are allowed. -/
theorem finite_distances (B : Background) (M N : Model) :
    (range fun g => dist (M.event B) (alignment B g (N.event B))).Finite := by
  let d := fun g => dist (M.event B) (alignment B g (N.event B))
  let p := wordMass B.law M.words
  let q := wordMass B.law N.words
  apply (((candidates M N).finite_toSet.image d).insert (1 - p * q / (p + q - p * q))).subset
  rintro _ ⟨g, rfl⟩
  by_cases hg : g ∈ candidates M N
  · exact .inr ⟨g, hg, rfl⟩
  · exact .inl (disjoint_distance B M N g (disjoint_of_outside M N g hg))

/-- The space of raw PWM-threshold pairs for a fixed background. -/
def Models (_B : Background) := Model

/-- Optimize over all relative integer shifts and both strand orientations. -/
def distance (B : Background) (M N : Model) : ℝ := orbitDist (alignment B) (M.event B) (N.event B)

/-- For a nonempty threshold model pair under a full-support, strand-symmetric i.i.d. law,
the infimum of the fixed-alignment distances over all integer shifts and both orientations
is attained. -/
theorem distance_attained (B : Background) (M N : Model) :
    ∃ g, dist (M.event B) (alignment B g (N.event B)) = distance B M N :=
  orbitDist_attained _ (finite_distances B M N)


/-- It suffices to test the explicit finite set `candidates`: placing the second model just
after the first already realizes the constant value of all the omitted, disjoint placements. -/
theorem distance_attained_in_candidates (B : Background) (M N : Model) :
    ∃ g ∈ candidates M N, dist (M.event B) (alignment B g (N.event B)) = distance B M N := by
  obtain ⟨g, hg⟩ := distance_attained B M N
  by_cases h : g ∈ candidates M N
  · exact ⟨g, h, hg⟩
  let u := DihedralGroup.r (n := 0) (M.width : ℤ)
  have hu : u ∈ candidates M N := by
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨(M.width : ℤ), Finset.mem_Icc.mpr (by constructor <;> omega), rfl⟩
  refine ⟨u, hu, ?_⟩
  rw [← hg, disjoint_distance B M N g (disjoint_of_outside M N g h), disjoint_distance]
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz'
  change (0 : ℤ) + i.val = z at hi
  change (M.width : ℤ) + j.val = z at hj
  have := i.isLt
  omega

/-- The optimized distance is one minus the greatest aligned similarity. -/
theorem distance_eq_one_sub_max (B : Background) (M N : Model) :
    distance B M N = 1 - ⨆ g, (1 - dist (M.event B) (alignment B g (N.event B))) := by
  obtain ⟨g, hg⟩ := distance_attained B M N
  have upper h : 1 - dist (M.event B) (alignment B h (N.event B)) ≤ 1 - distance B M N :=
    sub_le_sub_left (orbitDist_le _ _ _ h) _
  have hm := le_ciSup (f := fun h => 1 - dist (M.event B) (alignment B h (N.event B)))
    ⟨_, forall_mem_range.mpr upper⟩ g
  rw [hg] at hm
  rw [le_antisymm (ciSup_le upper) hm]
  exact (sub_sub_cancel 1 _).symm

-- The three pseudometric axioms of `distance B`, for the instance below and `bindingModels_metric`.
private theorem distance_pseudometric (B : Background) :
    (∀ M : Model, distance B M M = 0) ∧ (∀ M N : Model, distance B M N = distance B N M) ∧
      ∀ M N O : Model, distance B M O ≤ distance B M N + distance B N O :=
  ⟨fun M => orbitDist_self _ (M.event B), fun M N => orbitDist_comm _ (M.event B) (N.event B),
    fun M N O => orbitDist_triangle _ (M.event B) (N.event B) (O.event B)⟩

-- The pseudometric space on raw PWM-threshold pairs whose distance is `distance B`.
noncomputable instance (B : Background) : PseudoMetricSpace (Models B) where
  dist := distance B
  dist_self := by exact (distance_pseudometric B).1
  dist_comm := by exact (distance_pseudometric B).2.1
  dist_triangle := by exact (distance_pseudometric B).2.2

/-- For nonempty models under a full-support, strand-symmetric i.i.d. background, optimized
distance zero means literal equality of the two threshold events in some common frame. -/
theorem distance_zero_iff (B : Background) (M N : Model) :
    distance B M N = 0 ↔ ∃ g, (M.event B).carrier = frame g ⁻¹' (N.event B).carrier := by
  rw [distance, orbitDist_eq_zero_iff _ (finite_distances B M N)]
  apply exists_congr
  intro g
  exact ⟨congrArg Event.carrier, fun h => Subtype.ext (TopologicalSpace.Clopens.ext h)⟩

/-- The metric space of binding-word sets modulo padding, shifts and reverse complementation. -/
abbrev BindingModels (B : Background) := SeparationQuotient (Models B)


/-- Word-for-word agreement without an alignment. The equality of widths transports indices,
not matrices: the entries and thresholds may be entirely different. -/
def Model.SameWords (M N : Model) : Prop :=
  ∃ h : M.width = N.width, ∀ u, u ∈ M.words ↔ (fun j => u (Fin.cast h.symm j)) ∈ N.words

private theorem sameWords_iff (B : Background) {M N : Model} (h : M.width = N.width) :
    M.SameWords N ↔ M.event B = N.event B := by
  cases M with | mk m U t hu =>
    cases N with | mk n V s hv =>
      change m = n at h
      subst n
      constructor
      · rintro ⟨_, he⟩
        apply Subtype.ext
        apply TopologicalSpace.Clopens.ext
        ext x
        exact he (x ∘ origin m)
      · intro he
        refine ⟨rfl, fun u => ?_⟩
        obtain ⟨x, hx⟩ := (origin m).injective.surjective_comp_right (γ := Fin 4) u
        subst u
        exact Set.ext_iff.mp (congrArg Event.carrier he) x

private theorem translate_orient (B : Background) (N : Model) (g : DihedralGroup 0) :
    ∃ (flip : Bool) (k : ℤ), alignment B g (N.event B) =
      alignment B (.r k) ((if flip then N.reverseComplement else N).event B) := by
  cases g with
  | r k => exact ⟨false, k, rfl⟩
  | sr a =>
    change ℤ at a
    refine ⟨true, 1 - (N.width : ℤ) - a, ?_⟩
    simp only [ite_true, Model.event_reverseComplement]
    rw [← IsometryEquiv.mul_apply, ← map_mul]
    apply congrArg (fun z : ℤ => alignment B (.sr z) (N.event B))
    change a = (1 - (N.width : ℤ)) - (1 - N.width - a)
    omega

/-- For nonempty models under a full-support, strand-symmetric i.i.d. background, optimized
distance zero is equivalent to equality of the finite word sets after optionally reverse-
complementing the second matrix and padding both to a common width.
In particular this formulation of the equivalence needs no infinite test sequences. -/
theorem distance_zero_iff_padded_words (B : Background) (M N : Model) :
    distance B M N = 0 ↔ ∃ (flip : Bool) (l r l' r' : ℕ),
      (M.pad l r).SameWords ((if flip then N.reverseComplement else N).pad l' r') := by
  rw [distance, orbitDist_eq_zero_iff _ (finite_distances B M N)]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨b, k, hk⟩ := translate_orient B N g
    let V := if b then N.reverseComplement else N
    let l := (-k).toNat
    let l' := k.toNat
    have hshift : (l : ℤ) + k = l' := by dsimp [l, l']; omega
    refine ⟨b, l, l' + V.width, l', l + M.width, ?_⟩
    apply (sameWords_iff B (M := M.pad l (l' + V.width)) (N := V.pad l' (l + M.width))
      (by change l + (M.width + (l' + V.width)) = l' + (V.width + (l + M.width)); omega)).mpr
    rw [Model.event_pad, Model.event_pad, hg, hk, ← IsometryEquiv.mul_apply, ← map_mul]
    exact congrArg (fun z : ℤ => alignment B (.r z) (V.event B)) hshift
  · rintro ⟨b, l, r, l', r', h⟩
    let V := if b then N.reverseComplement else N
    have he := (sameWords_iff B h.choose).mp h
    rw [Model.event_pad, Model.event_pad] at he
    let a := DihedralGroup.r (n := 0) (l : ℤ)
    let c := DihedralGroup.r (n := 0) (l' : ℤ)
    have hc : M.event B = alignment B (a⁻¹ * c) (V.event B) := by
      rw [map_mul, IsometryEquiv.mul_apply, map_inv]
      apply (alignment B a).injective
      rw [IsometryEquiv.apply_inv_self]
      exact he
    cases b with
    | false => exact ⟨_, hc⟩
    | true =>
      change M.event B = alignment B (a⁻¹ * c) (N.reverseComplement.event B) at hc
      rw [Model.event_reverseComplement, ← IsometryEquiv.mul_apply, ← map_mul] at hc
      exact ⟨_, hc⟩

/-- For nonempty models under a full-support, strand-symmetric i.i.d. law, two points of the
quotient metric space coincide precisely when their finite word sets agree after padding to a
common width and optionally reverse-complementing the second model. -/
theorem bindingModels_eq_iff (B : Background) (M N : Models B) :
    (SeparationQuotient.mk M : BindingModels B) = SeparationQuotient.mk N ↔
      ∃ (flip : Bool) (l r l' r' : ℕ),
        (M.pad l r).SameWords ((if flip then N.reverseComplement else N).pad l' r') := by
  rw [← dist_eq_zero, SeparationQuotient.dist_mk]
  exact distance_zero_iff_padded_words B M N

/-- **Jaccard metric on thresholded PWM models.** For a background `B` (an i.i.d. law with
positive letter masses, equal on complementary letters), the all-shifts distance `distance B` is
a pseudometric on PWM-threshold pairs (each accepting a nonempty set of words, as `Model`
requires, so that every Jaccard ratio has a positive denominator): `distance B M M = 0`,
`distance B M N = distance B N M` and `distance B M O ≤ distance B M N + distance B N O`. It
descends to a metric on `BindingModels B`: the distance between the classes of `M` and `N` is
`distance B M N`, and two classes at distance zero are equal. Two models have the same class
exactly when their word sets agree after padding both with zero columns to a common width and
optionally reverse-complementing the second. -/
theorem bindingModels_metric (B : Background) :
    ((∀ M : Model, distance B M M = 0) ∧ (∀ M N : Model, distance B M N = distance B N M) ∧
      ∀ M N O : Model, distance B M O ≤ distance B M N + distance B N O) ∧
    (∀ M N : Models B,
      dist (SeparationQuotient.mk M : BindingModels B) (SeparationQuotient.mk N) = distance B M N) ∧
    (∀ x y : BindingModels B, dist x y = 0 → x = y) ∧
    ∀ M N : Models B, (SeparationQuotient.mk M : BindingModels B) = SeparationQuotient.mk N ↔
      ∃ (flip : Bool) (l r l' r' : ℕ),
        (M.pad l r).SameWords ((if flip then N.reverseComplement else N).pad l' r') :=
  ⟨distance_pseudometric B, fun M N => SeparationQuotient.dist_mk M N, fun _ _ => dist_eq_zero.mp,
    bindingModels_eq_iff B⟩

end Cslib.Bioinformatics.Motifs.PWM.Alignment
