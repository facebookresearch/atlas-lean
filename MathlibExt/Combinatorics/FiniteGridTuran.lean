/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import MathlibExt.Algebra.Order.Floor.DivStep
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Comparing discrete and continuous extremal functions in finite dimensions

Thicken each occupied cell by an open cube smaller than all positive coordinate gaps.
Conversely, sample a continuous competitor on translates of a grid spaced farther apart
than the full coordinate span. One common offset preserves coordinates shared by pattern
points, and averaging over offsets recovers the competitor's volume. This generalizes
the planar grid argument in `ContinuousTuranDiscreteLowerBound`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Containment of a point pattern in d-dimensional grid cells.** Let $d$ be a natural number,
let $A \subseteq \mathbb{N}^d$ be a set of cells and let $P \subseteq \mathbb{R}^d$. Then $A$
contains $P$ when there are maps $f_1, \dots, f_d : \mathbb{R} \to \mathbb{N}$ such that each $f_i$
is strictly increasing on the set $\{p_i : p \in P\}$ of $i$-th coordinates of points of $P$, and
$(f_1(p_1), \dots, f_d(p_d)) \in A$ for every $p \in P$.

For finite $P$ this is containment of the $d$-dimensional 0-1 matrix $M_P$ of $P$ in the 0-1
matrix whose ones are the cells of $A$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 5
(containment of `d`-dimensional 0-1 matrices and the matrix `M_P`). -/
public def CellsContainPatternD {d : ℕ} (A : Set (Fin d → ℕ)) (P : Set (Fin d → ℝ)) : Prop :=
  ∃ f : Fin d → ℝ → ℕ, (∀ i, StrictMonoOn (f i) ((fun p => p i) '' P)) ∧
    ∀ p ∈ P, (fun i => f i (p i)) ∈ A

/-- **Extremal function of a $d$-dimensional pattern.** For natural numbers $d$ and $n$ and a set
$P \subseteq \mathbb{R}^d$, say that a set $A$ of cells of $\mathbb{N}^d$ contains $P$ when there
are maps $f_1, \dots, f_d$ to $\mathbb{N}$, each $f_i$ strictly increasing on the $i$-th
coordinates of the points of $P$, with $(f_1(p_1), \dots, f_d(p_d)) \in A$ for every $p \in P$.
Then $\operatorname{ex}(n, M_P, d)$ is the largest number of cells of a set of cells of the grid
$\{0, \dots, n - 1\}^d$ that does not contain $P$, and is $0$ when every such set contains $P$.
For finite $P$ this is the $d$-dimensional 0-1 matrix extremal function of the matrix $M_P$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 5
(definitions of `ex(n, M, d)` and of `M_P`). -/
public noncomputable def patternExD (d n : ℕ) (P : Set (Fin d → ℝ)) : ℕ :=
  sSup {k | ∃ A : Finset (Fin d → ℕ), (∀ a ∈ A, ∀ i, a i < n) ∧ A.card = k ∧
    ¬ CellsContainPatternD (A : Set (Fin d → ℕ)) P}

namespace FiniteGridComparison

open Set MeasureTheory
open scoped ENNReal

private abbrev lattice (d n : ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.range n)

private lemma grid_bounds {d n : ℕ} {A : Finset (Fin d → ℕ)} (h : ∀ a ∈ A, ∀ i, a i < n) :
    A ⊆ lattice d n := fun a ha => Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (h a ha i)

private lemma bounded {d n : ℕ} {P : Set (Fin d → ℝ)} :
    BddAbove {k | ∃ A : Finset (Fin d → ℕ), (∀ a ∈ A, ∀ i, a i < n) ∧ A.card = k ∧
      ¬ CellsContainPatternD (A : Set (Fin d → ℕ)) P} := by
  refine ⟨(lattice d n).card, ?_⟩
  rintro k ⟨A, hA, rfl, _⟩
  exact Finset.card_le_card (grid_bounds hA)

-- Use open cubes so that distinct cells are disjoint and scaled floor recovers the cell.
private lemma thicken {d n : ℕ} {P : Set (Fin d → ℝ)} {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hsep : ∀ i, ∀ p ∈ P, ∀ q ∈ P, p i < q i → δ ≤ q i - p i)
    {A : Finset (Fin d → ℕ)} (hA : ∀ a ∈ A, ∀ i, a i < n)
    (hfree : ¬ CellsContainPatternD (A : Set (Fin d → ℕ)) P) :
    (A.card : ℝ) * δ ^ d ≤ opxD d n P := by
  let I (k : ℕ) := Ioo ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)
  let box (a : Fin d → ℕ) := univ.pi fun i => I (a i)
  let U := ⋃ a ∈ A, box a
  have hopen (a) : IsOpen (box a) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hbox (a) : volume (box a) = ENNReal.ofReal δ ^ d := by
    have hI (k) : volume (I k) = ENNReal.ofReal δ := by rw [Real.volume_Ioo]; congr 1; ring
    simp only [box, volume_pi_pi, hI, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hUn : U ⊆ Icc 0 (fun _ => (n : ℝ)) := by
    intro x hx; obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp hx
    have h i := mem_univ_pi.mp hx i
    refine ⟨fun i => (mul_nonneg (Nat.cast_nonneg _) hδ.le).trans (h i).1.le, fun i => ?_⟩
    have hbound : (a i : ℝ) + 1 ≤ n := by exact_mod_cast hA a ha i
    exact (h i).2.le.trans ((mul_le_of_le_one_right (by positivity) hδ₁).trans hbound)
  let idx (x : ℝ) := ⌊x / δ⌋₊
  have index_eq {k : ℕ} {x : ℝ} (h : x ∈ I k) : idx x = k :=
    Nat.floor_eq_on_Ico k _ ⟨(le_div_iff₀ hδ).mpr h.1.le, (div_lt_iff₀ hδ).mpr h.2⟩
  have hdisj : (A : Set (Fin d → ℕ)).PairwiseDisjoint box := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun x hx hy => ne (funext fun i =>
      (index_eq (mem_univ_pi.mp hx i)).symm.trans (index_eq (mem_univ_pi.mp hy i)))
  have hvol : volume.real U = (A.card : ℝ) * δ ^ d := by
    rw [measureReal_biUnion_finset hdisj (fun a _ => (hopen a).measurableSet)
      (fun a _ => by simp [hbox])]
    simp [measureReal_def, hbox, ENNReal.toReal_pow, hδ.le]
  rw [← hvol]
  apply volumeReal_le_opxD (isOpen_biUnion fun a _ => hopen a) hUn
  rintro ⟨f, expand, hf⟩; apply hfree
  refine ⟨fun i => idx ∘ f i, ?_, ?_⟩
  · rintro i _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    have hgap := (hsep i p hp q hq hpq).trans (expand i q hq p hp hpq)
    exact Nat.floor_div_lt_floor_div_of_add_le hδ ((hUn (hf p hp)).1 i) (by linarith)
  · intro p hp; obtain ⟨a, ha, hm⟩ := mem_iUnion₂.mp (hf p hp)
    have he : (fun i => idx (f i (p i))) = a := funext fun i => index_eq (mem_univ_pi.mp hm i)
    exact he.symm ▸ ha

private def coords {d : ℕ} (P : Set (Fin d → ℝ)) := ⋃ i : Fin d, (fun p => p i) '' P

private lemma coord_mem {d : ℕ} {P : Set (Fin d → ℝ)} (i) {p} (hp : p ∈ P) : p i ∈ coords P :=
  mem_iUnion.mpr ⟨i, p, hp, rfl⟩

private lemma coords_finite {d : ℕ} {P : Set (Fin d → ℝ)} (hP : P.Finite) : (coords P).Finite :=
  finite_iUnion fun i => hP.image (fun p => p i)

private lemma lower {d : ℕ} {P : Set (Fin d → ℝ)} (hP : P.Finite) :
    (fun n : ℕ => (patternExD d n P : ℝ)) =O[Filter.atTop] (fun n : ℕ => opxD d n P) := by
  obtain ⟨c, hc, hsep⟩ := (coords_finite hP).relatively_discrete
  let b := min c 1
  have hfin : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right c 1)
  let δ := b.toReal
  have hd : 0 < δ := ENNReal.toReal_pos (lt_min hc zero_lt_one).ne' hfin
  have hd₁ : δ ≤ 1 := by simpa [δ] using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right c 1)
  have gap i p (hp : p ∈ P) q (hq : q ∈ P) (hlt : p i < q i) : δ ≤ q i - p i := by
    have H := (min_le_left c 1).trans (hsep _ (coord_mem i hq) _ (coord_mem i hp) hlt.ne')
    simpa only [edist_dist, Real.dist_eq, abs_of_pos (sub_pos.mpr hlt),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le)] using ENNReal.toReal_mono (edist_ne_top _ _) H
  apply Asymptotics.IsBigO.of_bound (δ ^ d)⁻¹
  apply Filter.Eventually.of_forall; intro n
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (opxD_nonneg ..)]
  have hnonneg := mul_nonneg (inv_nonneg.mpr (pow_nonneg hd.le d)) (opxD_nonneg d n P)
  calc
    (patternExD d n P : ℝ) ≤ (⌊(δ ^ d)⁻¹ * opxD d n P⌋₊ : ℕ) := by
      apply Nat.cast_le.mpr; apply csSup_le'
      rintro _ ⟨A, hA, rfl, hf⟩
      rw [Nat.le_floor_iff hnonneg, inv_mul_eq_div, le_div_iff₀ (pow_pos hd d)]
      exact thicken hd hd₁ gap hA hf
    _ ≤ _ := Nat.floor_le hnonneg

private def corner {d : ℕ} (L : ℝ) (a : Fin d → ℕ) : Fin d → ℝ := fun i => a i * L

-- Every occupied sample is taken with the same translate, unlike independent points in tiles.
open scoped Classical in
private lemma sample_bound {d n : ℕ} {P S : Set (Fin d → ℝ)} {L : ℝ} (hL : 0 ≤ L)
    (hspan : ∀ i, ∀ p ∈ P, ∀ q ∈ P, q i - p i ≤ L) (hf : ¬ ContainsPatternD S P)
    (t : Fin d → ℝ) :
    ((lattice d n).filter (fun a => corner L a + t ∈ S)).card ≤ patternExD d n P := by
  classical
  let A := (lattice d n).filter (fun a => corner L a + t ∈ S)
  apply le_csSup bounded
  refine ⟨A, fun a ha i => Finset.mem_range.mp
    (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 i), rfl, ?_⟩
  rintro ⟨f, hmono, hmem⟩
  apply hf
  refine ⟨fun i x => (f i x : ℝ) * L + t i, ?_, fun p hp => (Finset.mem_filter.mp (hmem p hp)).2⟩
  intro i p hp q hq hlt
  have hstep : (f i (q i) : ℝ) + 1 ≤ f i (p i) := by
    exact_mod_cast Nat.succ_le_of_lt (hmono i (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) hlt)
  linarith only [mul_le_mul_of_nonneg_right hstep hL, hspan i q hq p hp]

private lemma average {d n : ℕ} {P S : Set (Fin d → ℝ)} {L : ℝ} (hL : 2 ≤ L) (hn : 0 < n)
    (hspan : ∀ i, ∀ p ∈ P, ∀ q ∈ P, q i - p i ≤ L) (hS : MeasurableSet S)
    (hSn : S ⊆ Icc 0 (fun _ => (n : ℝ))) (hf : ¬ ContainsPatternD S P) :
    volume.real S ≤ L ^ d * (patternExD d n P : ℝ) := by
  classical
  let G := lattice d n
  let W : Set (Fin d → ℝ) := univ.pi fun _ => Ico 0 L
  let I (k : ℕ) := Ico ((k : ℝ) * L) (((k : ℝ) + 1) * L)
  let tile (a : Fin d → ℕ) := univ.pi fun i => I (a i)
  let sample (a : Fin d → ℕ) := (corner L a + ·) ⁻¹' S
  let μ := (volume : Measure (Fin d → ℝ)).restrict W
  have hL₀ : 0 < L := by linarith
  have index_eq {k : ℕ} {x : ℝ} (hx : x ∈ I k) : ⌊x / L⌋₊ = k :=
    Nat.floor_eq_on_Ico k _ ⟨(le_div_iff₀ hL₀).mpr hx.1, (div_lt_iff₀ hL₀).mpr hx.2⟩
  have sections : (⋃ a ∈ G, S ∩ tile a) = S := by
    refine Subset.antisymm (iUnion₂_subset fun a _ => inter_subset_left) ?_
    intro x hx
    let a (i : Fin d) := ⌊x i / L⌋₊
    have hx₀ (i) : 0 ≤ x i / L := div_nonneg ((hSn hx).1 i) hL₀.le
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine mem_iUnion₂.mpr ⟨a, Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr ?_), hx,
      mem_univ_pi.mpr (fun i => ?_)⟩
    · have hx : x i < (n : ℝ) * L := ((hSn hx).2 i).trans_lt (by nlinarith)
      exact (Nat.floor_lt (hx₀ i)).mpr ((div_lt_iff₀ hL₀).mpr hx)
    · exact ⟨(le_div_iff₀ hL₀).mp (Nat.floor_le (hx₀ i)),
        (div_lt_iff₀ hL₀).mp (Nat.lt_floor_add_one (x i / L))⟩
  have dis : (G : Set (Fin d → ℕ)).PairwiseDisjoint (fun a => S ∩ tile a) := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun x ha hb => ne (funext fun i =>
      (index_eq (mem_univ_pi.mp ha.2 i)).symm.trans (index_eq (mem_univ_pi.mp hb.2 i)))
  have pres (a : Fin d → ℕ) : MeasurePreserving (corner L a + ·) volume volume :=
    measurePreserving_add_left _ _
  have meas (a) : MeasurableSet (sample a) := (pres a).measurable hS
  have pre (a : Fin d → ℕ) : (corner L a + ·) ⁻¹' tile a = W := by
    ext x; change (corner L a + x ∈ univ.pi _) ↔ x ∈ univ.pi _
    simp only [mem_univ_pi, I, mem_Ico, corner, Pi.add_apply]
    apply forall_congr'; intro i; constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have sum : volume S = ∑ a ∈ G, μ (sample a) := by
    rw [← sections, measure_biUnion_finset dis (fun a _ => hS.inter (MeasurableSet.univ_pi
      fun i => (measurableSet_Ico : MeasurableSet (I (a i)))))]
    apply Finset.sum_congr rfl; intro a _
    rw [Measure.restrict_apply (meas a), ← pre a, ← preimage_inter]
    exact ((pres a).measure_preimage (hS.inter (MeasurableSet.univ_pi fun _ =>
      measurableSet_Ico)).nullMeasurableSet).symm
  let f (a : Fin d → ℕ) := (sample a).indicator (fun _ => (1 : ℝ≥0∞))
  have havg : volume S ≤ (patternExD d n P : ℝ≥0∞) * volume W := by
    calc
      volume S = ∫⁻ t, (∑ a ∈ G, f a t) ∂μ := by
        rw [sum, lintegral_finsetSum _ (fun a _ => measurable_const.indicator (meas a))]
        exact Finset.sum_congr rfl fun a _ => (lintegral_indicator_one (meas a)).symm
      _ ≤ ∫⁻ _ : Fin d → ℝ, (patternExD d n P : ℝ≥0∞) ∂μ := by
        apply lintegral_mono; intro t
        have eq : ∑ a ∈ G, f a t = ((G.filter fun a => corner L a + t ∈ S).card : ℝ≥0∞) := by
          rw [← Finset.sum_boole]
          exact Finset.sum_congr rfl fun a _ => by simp [f, sample, indicator_apply]
        change (∑ a ∈ G, f a t) ≤ _
        rw [eq]
        change (((lattice d n).filter (fun a => corner L a + t ∈ S)).card : ℝ≥0∞) ≤
          (patternExD d n P : ℝ≥0∞)
        exact_mod_cast sample_bound (n := n) hL₀.le hspan hf t
      _ = _ := by simp [μ]
  have vol : volume W = ENNReal.ofReal L ^ d := by simp [W, volume_pi_pi, Real.volume_Ico]
  rw [vol] at havg
  have finite : (patternExD d n P : ℝ≥0∞) * ENNReal.ofReal L ^ d ≠ ∞ := by finiteness
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hL₀.le, mul_comm] using ENNReal.toReal_mono finite havg

private lemma upper {d : ℕ} {P : Set (Fin d → ℝ)} (hP : P.Finite) :
    (fun n : ℕ => opxD d n P) =O[Filter.atTop] (fun n : ℕ => (patternExD d n P : ℝ)) := by
  obtain ⟨u, hu⟩ := (coords_finite hP).bddAbove
  obtain ⟨l, hl⟩ := (coords_finite hP).bddBelow
  let L := max 2 (u - l)
  have hL : 2 ≤ L := le_max_left ..
  apply Asymptotics.IsBigO.of_bound (L ^ d)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Real.norm_of_nonneg (opxD_nonneg ..), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hL₀ : 0 ≤ L := by linarith
  apply (opxD_le_iff (mul_nonneg (pow_nonneg hL₀ _) (Nat.cast_nonneg _))).mpr
  intro S ho hSn hfree
  apply average hL hn _ ho.measurableSet hSn hfree
  intro i p hp q hq
  exact (sub_le_sub (hu (coord_mem i hq)) (hl (coord_mem i hp))).trans (le_max_right ..)

end FiniteGridComparison

/-- **Higher-dimensional continuous Turán numbers versus extremal functions.** Let $d$ be a
natural number and let $P \subseteq \mathbb{R}^d$ be finite. Then the $d$-dimensional continuous
Turán number $\mathrm{opx}(n, P, d)$ and the $d$-dimensional 0-1 matrix extremal function
$\mathrm{ex}(n, M_P, d)$ of $P$ satisfy $\mathrm{opx}(n, P, d) = \Theta(\mathrm{ex}(n, M_P, d))$
as the natural number $n$ tends to infinity, with constants depending on $P$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Theorem 5.11
(`integers-2024-A1-thm-5-11`). -/
public theorem opxD_isTheta_patternExD {d : ℕ} {P : Set (Fin d → ℝ)} (hP : P.Finite) :
    (fun n : ℕ => opxD d n P) =Θ[Filter.atTop] (fun n : ℕ => (patternExD d n P : ℝ)) :=
  ⟨FiniteGridComparison.upper hP, FiniteGridComparison.lower hP⟩

end

end MetaMathlibExt
