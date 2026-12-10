/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Function.Lusin
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.TietzeExtension

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MathlibExt.MeasureTheory.Function.LuzinRealLine

/-!
# Luzin's theorem on the real line

Luzin's theorem for Borel measurable functions on the real line with Lebesgue measure: such a
function is continuous on a closed set whose complement has arbitrarily small measure, and it
agrees there with a continuous function on the whole line. We also show that a subset of the real
line from which every continuous function extends continuously to the whole line is closed.

The proofs work one open interval $(m, m + 1)$, $m \in \mathbb{Z}$, at a time: each piece has
finite measure, so the finite-measure Lusin theorem and inner regularity apply, and closed sets
chosen inside these disjoint intervals have a closed union.
-/

/-- Closed sets chosen inside the intervals `(m, m + 1)` have a closed union. -/
private lemma isClosed_iUnion_of_subset_Ioo {K : ℤ → Set ℝ} (hK : ∀ m, IsClosed (K m))
    (hsub : ∀ m, K m ⊆ Ioo (m : ℝ) (m + 1)) : IsClosed (⋃ m, K m) := by
  refine LocallyFinite.isClosed_iUnion ?_ hK
  intro x
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  refine (Set.finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 1)).subset ?_
  rintro m ⟨y, hyK, hy⟩
  obtain ⟨h1, h1'⟩ := hsub m hyK
  obtain ⟨hy, hy'⟩ := hy
  have hfl := Int.floor_le x
  have hfl' := Int.lt_floor_add_one x
  have hlo : ⌊x⌋ - 2 < m + 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have hhi : m < ⌊x⌋ + 2 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  simp only [mem_Icc]
  omega

/-- The union of sets chosen inside the intervals `(m, m + 1)` meets `(m, m + 1)` exactly in the
`m`-th set. -/
private lemma iUnion_inter_Ioo {K : ℤ → Set ℝ} (hsub : ∀ m, K m ⊆ Ioo (m : ℝ) (m + 1)) (m : ℤ) :
    (⋃ n, K n) ∩ Ioo (m : ℝ) (m + 1) = K m := by
  ext y
  constructor
  · rintro ⟨hy, hym⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    obtain ⟨h1, h1'⟩ := hsub n hn
    obtain ⟨hym, hym'⟩ := hym
    have hnm : n = m := by
      have : n < m + 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
      have : m < n + 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
      omega
    exact hnm ▸ hn
  · intro hy
    exact ⟨mem_iUnion.2 ⟨m, hy⟩, hsub m hy⟩

/-- A function continuous on each of sets chosen inside the intervals `(m, m + 1)` is continuous
on their union. -/
private lemma continuousOn_iUnion_of_subset_Ioo {g : ℝ → ℝ} {K : ℤ → Set ℝ}
    (hsub : ∀ m, K m ⊆ Ioo (m : ℝ) (m + 1)) (hg : ∀ m, ContinuousOn g (K m)) :
    ContinuousOn g (⋃ m, K m) := by
  intro x hx
  obtain ⟨m, hm⟩ := mem_iUnion.1 hx
  have hU : Ioo (m : ℝ) (m + 1) ∈ 𝓝 x := Ioo_mem_nhds (hsub m hm).1 (hsub m hm).2
  rw [← continuousWithinAt_inter hU, iUnion_inter_Ioo hsub m]
  exact hg m x hm

/-- Outside the integers, a set is covered by its pieces in the intervals `(m, m + 1)`. -/
private lemma volume_sdiff_iUnion_le (A : Set ℝ) (K : ℤ → Set ℝ) :
    volume (A \ ⋃ m, K m) ≤ ∑' m : ℤ, volume ((A ∩ Ioo (m : ℝ) (m + 1)) \ K m) := by
  have hsub : A \ ⋃ m, K m ⊆
      range ((↑) : ℤ → ℝ) ∪ ⋃ m : ℤ, (A ∩ Ioo (m : ℝ) (m + 1)) \ K m := by
    rintro x ⟨hxA, hxK⟩
    by_cases hx : x ∈ range ((↑) : ℤ → ℝ)
    · exact Or.inl hx
    · refine Or.inr (mem_iUnion.2 ⟨⌊x⌋, ⟨hxA, ?_, Int.lt_floor_add_one x⟩,
        fun h => hxK (mem_iUnion.2 ⟨_, h⟩)⟩)
      exact lt_of_le_of_ne (Int.floor_le x) fun h => hx ⟨_, h⟩
  calc volume (A \ ⋃ m, K m)
      ≤ volume (range ((↑) : ℤ → ℝ) ∪ ⋃ m : ℤ, (A ∩ Ioo (m : ℝ) (m + 1)) \ K m) :=
        measure_mono hsub
    _ ≤ volume (range ((↑) : ℤ → ℝ)) +
          volume (⋃ m : ℤ, (A ∩ Ioo (m : ℝ) (m + 1)) \ K m) := measure_union_le _ _
    _ = volume (⋃ m : ℤ, (A ∩ Ioo (m : ℝ) (m + 1)) \ K m) := by
        rw [(countable_range _).measure_zero volume, zero_add]
    _ ≤ ∑' m : ℤ, volume ((A ∩ Ioo (m : ℝ) (m + 1)) \ K m) := measure_iUnion_le _

private lemma volume_inter_Ioo_ne_top (A : Set ℝ) (m : ℤ) :
    volume (A ∩ Ioo (m : ℝ) (m + 1)) ≠ ∞ :=
  ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono inter_subset_right)

/-- Every Borel subset of the real line contains a closed set whose complement in it has
Lebesgue measure as small as we like, even when the set has infinite measure. -/
private lemma exists_isClosed_subset_volume_sdiff_lt {A : Set ℝ} (hA : MeasurableSet A)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ F ⊆ A, IsClosed F ∧ volume (A \ F) < ε := by
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable hε ℤ
  have h : ∀ m : ℤ, ∃ F ⊆ A ∩ Ioo (m : ℝ) (m + 1), IsClosed F ∧
      volume ((A ∩ Ioo (m : ℝ) (m + 1)) \ F) < δ m := fun m =>
    (hA.inter measurableSet_Ioo).exists_isClosed_sdiff_lt (volume_inter_Ioo_ne_top A m)
      (by exact_mod_cast (hδpos m).ne')
  choose F hFA hFc hFμ using h
  refine ⟨⋃ m, F m, iUnion_subset fun m => (hFA m).trans inter_subset_left,
    isClosed_iUnion_of_subset_Ioo hFc fun m => (hFA m).trans inter_subset_right, ?_⟩
  calc volume (A \ ⋃ m, F m)
      ≤ ∑' m : ℤ, volume ((A ∩ Ioo (m : ℝ) (m + 1)) \ F m) := volume_sdiff_iUnion_le A F
    _ ≤ ∑' m : ℤ, (δ m : ℝ≥0∞) := tsum_le_tsum fun m => (hFμ m).le
    _ < ε := hδsum

/--
**Luzin's theorem on the real line.** Let $g : \mathbb{R} \to \mathbb{R}$ be Borel measurable:
$g^{-1}(B)$ is a Borel set for every Borel set $B \subseteq \mathbb{R}$. Then for every real
$\varepsilon > 0$ there is a closed set $F \subseteq \mathbb{R}$ whose complement has Lebesgue
measure $|\mathbb{R} \setminus F| < \varepsilon$ and such that the restriction $g|_F$ is a
continuous function on $F$ (with the topology $F$ inherits from $\mathbb{R}$).

Source: S. Axler, *Measure, Integration & Real Analysis*, Graduate Texts in Mathematics 282,
Springer, 2020, result 2.91 (Luzin's Theorem), §2E, p. 66.
-/
theorem exists_isClosed_volume_compl_lt_continuousOn {g : ℝ → ℝ} (hg : Measurable g) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ F : Set ℝ, IsClosed F ∧ volume Fᶜ < ENNReal.ofReal ε ∧ ContinuousOn g F := by
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable hε' ℤ
  have hhalf : ∀ m : ℤ, 0 < (δ m : ℝ) / 2 := fun m => half_pos (NNReal.coe_pos.2 (hδpos m))
  -- On each interval `(m, m + 1)`, the finite-measure Lusin theorem gives a compact set.
  have h1 : ∀ m : ℤ, ∃ K : Set ℝ, IsCompact K ∧
      volume.restrict (Ioo (m : ℝ) (m + 1)) Kᶜ < ENNReal.ofReal ((δ m : ℝ) / 2) ∧
        ContinuousOn g K := fun m =>
    Lusin.lusin (μ := volume.restrict (Ioo (m : ℝ) (m + 1))) hg (hhalf m)
  choose K hKc hKμ hKg using h1
  -- Shrink its part inside `(m, m + 1)` to a closed set.
  have h2 : ∀ m : ℤ, ∃ F ⊆ K m ∩ Ioo (m : ℝ) (m + 1), IsClosed F ∧
      volume ((K m ∩ Ioo (m : ℝ) (m + 1)) \ F) < ENNReal.ofReal ((δ m : ℝ) / 2) := fun m =>
    ((hKc m).measurableSet.inter measurableSet_Ioo).exists_isClosed_sdiff_lt
      (volume_inter_Ioo_ne_top _ m) (ENNReal.ofReal_pos.2 (hhalf m)).ne'
  choose F hFsub hFc hFμ using h2
  have hFIoo : ∀ m, F m ⊆ Ioo (m : ℝ) (m + 1) := fun m => (hFsub m).trans inter_subset_right
  refine ⟨⋃ m, F m, isClosed_iUnion_of_subset_Ioo hFc hFIoo, ?_,
    continuousOn_iUnion_of_subset_Ioo hFIoo fun m =>
      (hKg m).mono ((hFsub m).trans inter_subset_left)⟩
  rw [compl_eq_univ_sdiff]
  calc volume (univ \ ⋃ m, F m)
      ≤ ∑' m : ℤ, volume ((univ ∩ Ioo (m : ℝ) (m + 1)) \ F m) := volume_sdiff_iUnion_le _ _
    _ ≤ ∑' m : ℤ, (δ m : ℝ≥0∞) := tsum_le_tsum fun m => ?_
    _ < ENNReal.ofReal ε := hδsum
  have hcover : (univ ∩ Ioo (m : ℝ) (m + 1)) \ F m ⊆
      ((K m)ᶜ ∩ Ioo (m : ℝ) (m + 1)) ∪ ((K m ∩ Ioo (m : ℝ) (m + 1)) \ F m) := by
    rintro x ⟨⟨-, hx⟩, hxF⟩
    by_cases hxK : x ∈ K m
    · exact Or.inr ⟨⟨hxK, hx⟩, hxF⟩
    · exact Or.inl ⟨hxK, hx⟩
  have hKμ' : volume ((K m)ᶜ ∩ Ioo (m : ℝ) (m + 1)) < ENNReal.ofReal ((δ m : ℝ) / 2) := by
    rw [← Measure.restrict_apply (hKc m).measurableSet.compl]
    exact hKμ m
  calc volume ((univ ∩ Ioo (m : ℝ) (m + 1)) \ F m)
      ≤ volume ((K m)ᶜ ∩ Ioo (m : ℝ) (m + 1)) +
          volume ((K m ∩ Ioo (m : ℝ) (m + 1)) \ F m) :=
        (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((δ m : ℝ) / 2) + ENNReal.ofReal ((δ m : ℝ) / 2) :=
        add_le_add hKμ'.le (hFμ m).le
    _ = δ m := by
        rw [← ENNReal.ofReal_add (hhalf m).le (hhalf m).le, add_halves,
          ENNReal.ofReal_coe_nnreal]

/--
**Luzin's theorem on the real line, second version.** Let $E \subseteq \mathbb{R}$ be a Borel
set and let $g : E \to \mathbb{R}$ be Borel measurable: $g^{-1}(B)$ is a Borel subset of
$\mathbb{R}$ for every Borel set $B \subseteq \mathbb{R}$. Then for every real
$\varepsilon > 0$ there are a closed set $F \subseteq E$ with Lebesgue measure
$|E \setminus F| < \varepsilon$ and a continuous function $h : \mathbb{R} \to \mathbb{R}$ such
that $h(x) = g(x)$ for every $x \in F$.

The source assumes only $E \subseteq \mathbb{R}$; its definition of a Borel measurable function
on $E$ forces $E = g^{-1}(\mathbb{R})$ to be a Borel set.

Source: S. Axler, *Measure, Integration & Real Analysis*, Graduate Texts in Mathematics 282,
Springer, 2020, result 2.93 (Luzin's Theorem, second version), §2E, p. 68.
-/
theorem exists_isClosed_subset_continuous_eq {E : Set ℝ} (hE : MeasurableSet E) {g : E → ℝ}
    (hg : Measurable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ F ⊆ E, IsClosed F ∧ volume (E \ F) < ENNReal.ofReal ε ∧
      ∃ h : ℝ → ℝ, Continuous h ∧ ∀ x : E, (x : ℝ) ∈ F → h x = g x := by
  classical
  -- Extend `g` by `0` outside `E`.
  set g' : ℝ → ℝ := Function.extend Subtype.val g fun _ => 0
  have hg' : Measurable g' :=
    (MeasurableEmbedding.subtype_coe hE).measurable_extend hg measurable_const
  have hg'E : ∀ x : E, g' x = g x := fun x => Subtype.val_injective.extend_apply g _ x
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨C, hCc, hCμ, hCg⟩ := exists_isClosed_volume_compl_lt_continuousOn hg' hε2
  obtain ⟨F, hFsub, hFc, hFμ⟩ := exists_isClosed_subset_volume_sdiff_lt
    (hCc.measurableSet.inter hE) (ENNReal.ofReal_pos.2 hε2).ne'
  have hcont : Continuous (F.domRestrict g') :=
    (hCg.mono (hFsub.trans inter_subset_left)).domRestrict
  obtain ⟨H, hH⟩ := ContinuousMap.exists_restrict_eq hFc ⟨F.domRestrict g', hcont⟩
  refine ⟨F, hFsub.trans inter_subset_right, hFc, ?_, H, H.continuous, ?_⟩
  · have hcover : E \ F ⊆ Cᶜ ∪ ((C ∩ E) \ F) := by
      rintro x ⟨hxE, hxF⟩
      by_cases hxC : x ∈ C
      · exact Or.inr ⟨⟨hxC, hxE⟩, hxF⟩
      · exact Or.inl hxC
    calc volume (E \ F) ≤ volume (Cᶜ ∪ ((C ∩ E) \ F)) := measure_mono hcover
      _ ≤ volume Cᶜ + volume ((C ∩ E) \ F) := measure_union_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hCμ hFμ
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]
  · intro x hx
    have := congrArg (fun φ : C(F, ℝ) => φ ⟨x, hx⟩) hH
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk] at this
    rw [this]
    exact hg'E x

/--
**Sets from which every continuous function extends are closed.** Let $F \subseteq \mathbb{R}$
be such that every continuous function $g : F \to \mathbb{R}$, for the topology $F$ inherits from
$\mathbb{R}$, extends to a continuous function on $\mathbb{R}$: there is a continuous
$h : \mathbb{R} \to \mathbb{R}$ with $h(x) = g(x)$ for every $x \in F$. Then $F$ is a closed
subset of $\mathbb{R}$.

Source: S. Axler, *Measure, Integration & Real Analysis*, Graduate Texts in Mathematics 282,
Springer, 2020, Exercise 10 in Section 2E, p. 72.
-/
theorem isClosed_of_forall_exists_continuous_extension {F : Set ℝ}
    (hF : ∀ g : F → ℝ, Continuous g → ∃ h : ℝ → ℝ, Continuous h ∧ ∀ x : F, h x = g x) :
    IsClosed F := by
  rw [← closure_subset_iff_isClosed]
  intro a ha
  by_contra haF
  have hne : ∀ x : F, (x : ℝ) - a ≠ 0 := fun x =>
    sub_ne_zero.2 fun e => haF (e ▸ x.2)
  obtain ⟨h, hh, hhg⟩ := hF (fun x => ((x : ℝ) - a)⁻¹)
    ((continuous_subtype_val.sub continuous_const).inv₀ hne)
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.1 hh.continuousAt 1 one_pos
  have hM : 0 < |h a| + 1 := by positivity
  obtain ⟨y, hyF, hy⟩ := Metric.mem_closure_iff.1 ha (min δ (|h a| + 1)⁻¹)
    (lt_min hδ (inv_pos.2 hM))
  rw [dist_comm] at hy
  have h1 : dist (h y) (h a) < 1 := hδh (hy.trans_le (min_le_left _ _))
  have h2 : h y = (y - a)⁻¹ := hhg ⟨y, hyF⟩
  have hya : 0 < |y - a| := abs_pos.2 (hne ⟨y, hyF⟩)
  have h3 : |y - a| < (|h a| + 1)⁻¹ := by
    rw [← Real.dist_eq]; exact hy.trans_le (min_le_right _ _)
  have h4 : |h a| + 1 < |y - a|⁻¹ := (lt_inv_comm₀ hya hM).1 h3
  have h5 : |h y| < |h a| + 1 := by
    have := abs_sub_abs_le_abs_sub (h y) (h a)
    rw [Real.dist_eq] at h1
    linarith
  rw [h2, abs_inv] at h5
  linarith

end MathlibExt.MeasureTheory.Function.LuzinRealLine
