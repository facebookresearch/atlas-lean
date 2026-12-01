/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Geometry.LatticePointBoundaryCubes
public import MathlibExt.Geometry.LatticePointEnumerator
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lattice-point error bound and eventual asymptotics (ATLAS N385, final stage)

Source: `Atlas/NumberTheoryI/code/AnalyticClassNumber.lean`, lines 609--713
at revision `e8b31c5cb0bec89b487ce33fe525a2c0b0f8b9c6`.

This module is the final N385 stage: the reusable error bound (source
`lattice_count_error_bound`, lines 658--673) and the eventual asymptotic
(source `lattice_point_count_asymptotics`, lines 675--713). It completes
N385. It does not cover N386 (change of basis, source lines 715 onward).

Source-to-API map (all within lines 609--713 above):
- source `lattice_count_upper_sandwich` (lines 609--631) and
  `lattice_count_lower_sandwich` (lines 633--656) stay private here as
  `LatticePointAsymptotics.count_upper_le` and
  `LatticePointAsymptotics.count_lower_le`;
- the source per-chart set in `hFinBdry` is reused from
  `LipschitzImageCubeCount.integerCubeSet`, not duplicated;
- source `outerCubeSet_finite` is reused from
  `LatticePointCubeSandwich.finite_outerCubeSet`, not duplicated;
- source `cube_measure_sandwich` is reused from
  `LatticePointCubeSandwich.cube_measure_sandwich`, not duplicated;
- source `boundary_cubes_bound` is reused from
  `LatticePointBoundaryCubes.card_outer_le_card_inner_add_sum`,
  not duplicated;
- source `single_lipschitz_image_cube_count` is reused from
  `LipschitzImageCubeCount.exists_cubeCount_le_const_mul_pow`,
  not duplicated;
- source `lattice_count_error_bound` (lines 658--673) becomes
  `LatticePointAsymptotics.lattice_point_count_error_bound`, stated through
  the canonical `LatticePointEnumerator.latticeEnumerator`;
- source `lattice_point_count_asymptotics` (lines 675--713) becomes
  `LatticePointAsymptotics.lattice_point_count_asymptotics`, stated through
  the canonical `LatticePointEnumerator.latticeEnumerator`;
- the two elementary inclusions (scaled lattice-point indices lie in
  `outerCubeSet S t`; `innerCubeSet S t` lies in the scaled lattice-point
  indices) stay private;
- the raw integer subtype is bridged to the canonical
  `LatticePointEnumerator.latticePointSet` by
  `LatticePointAsymptotics.rawSubtypeEquivCanonicalPointSet`, with cardinal
  equality in `LatticePointAsymptotics.card_raw_eq_latticeEnumerator`.

The source hypotheses `hn : 0 < n`, `MeasurableSet S`, and
`volume S ≠ ⊤` are dropped: the reused APIs support dimension zero, and
boundedness already gives finite volume. The error bound generalizes the
chart domain from source `n - 1` to an independent `d`.

For a closed disc of radius $\sqrt{x}$ with $x \ge 1$, the lattice-point count differs
from its area by at most a constant times $\sqrt{x}$. The unit cubes at integer points
in the disc lie in a larger concentric disc, and the cubes meeting a smaller disc have
their corners in the original disc.

## References

* Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted Fractions with a
  Common Numerator*, Journal of Integer Sequences 27 (2024), Article 24.2.5, Theorem 20,
  p. 13, with references on p. 14, https://cs.uwaterloo.ca/journals/JIS/VOL27/Shor/shor3.pdf.
* Hans Rademacher, *Lectures on Elementary Number Theory*, Robert E. Krieger
  Publishing Co. (1977), Theorem 41.
* Emil Grosswald, *Representations of Integers as Sums of Squares*, Springer-Verlag
  (1985), Chapter 2, §7, pp. 20–22.
-/

@[expose] public section

open LatticePointBoundaryCubes LatticePointCubeSandwich LipschitzImageCubeCount
open scoped Pointwise

namespace LatticePointAsymptotics

/-- Scaled lattice-point indices are outer cube indices. -/
private theorem count_subset_outerCubeSet {n : ℕ} (S : Set (Fin n → ℝ))
    (t : ℝ) :
    {x : Fin n → ℤ | (fun i => (x i : ℝ) / t) ∈ S} ⊆ outerCubeSet S t := by
  intro x hx
  rw [mem_outerCubeSet_iff]
  refine ⟨fun i => (x i : ℝ), ?_, hx⟩
  rw [mem_integerUnitCube_iff]
  intro i
  exact ⟨le_refl _, lt_add_one _⟩

/-- Inner cube indices are scaled lattice-point indices. -/
private theorem innerCubeSet_subset_count {n : ℕ} (S : Set (Fin n → ℝ))
    (t : ℝ) :
    innerCubeSet S t ⊆
      {x : Fin n → ℤ | (fun i => (x i : ℝ) / t) ∈ S} := by
  intro v hv
  rw [mem_innerCubeSet_iff] at hv
  have hmem : (fun i => ((v i : ℤ) : ℝ)) ∈ integerUnitCube v :=
    mem_integerUnitCube_iff.mpr fun i => ⟨le_refl _, lt_add_one _⟩
  exact hv _ hmem

/-- Private real upper bound: the scaled count is at most volume plus charts. -/
private theorem count_upper_le {n d numMaps : ℕ} (S : Set (Fin n → ℝ))
    (hS : Bornology.IsBounded S)
    (maps : Fin numMaps → (↥(unitCube d) → (Fin n → ℝ)))
    (hCover : frontier S ⊆ ⋃ i, Set.range (maps i)) {t : ℝ} (ht : 0 < t)
    (hFinMaps : ∀ i, (integerCubeSet (maps i) t).Finite) :
    (Nat.card {x : Fin n → ℤ | (fun i => (x i : ℝ) / t) ∈ S} : ℝ) ≤
      (MeasureTheory.volume S).toReal * t ^ n +
        ∑ i, (Nat.card (integerCubeSet (maps i) t) : ℝ) := by
  have hfinOuter : (outerCubeSet S t).Finite := finite_outerCubeSet S hS ht
  have hSub : {x : Fin n → ℤ | (fun i => (x i : ℝ) / t) ∈ S} ⊆
      outerCubeSet S t :=
    count_subset_outerCubeSet S t
  have hCountR : (Nat.card {x : Fin n → ℤ | (fun i => (x i : ℝ) / t) ∈ S} : ℝ) ≤
      (Nat.card (outerCubeSet S t) : ℝ) := by
    have h := Set.ncard_le_ncard hSub hfinOuter
    simp only [← Nat.card_coe_set_eq] at h
    exact_mod_cast h
  have hCardR : (Nat.card (outerCubeSet S t) : ℝ) ≤
      (Nat.card (innerCubeSet S t) : ℝ) +
        ∑ i, (Nat.card (integerCubeSet (maps i) t) : ℝ) := by
    exact_mod_cast
      card_outer_le_card_inner_add_sum S maps hCover hfinOuter hFinMaps
  have hInnerLe : (Nat.card (innerCubeSet S t) : ℝ) ≤
      (MeasureTheory.volume S).toReal * t ^ n :=
    (cube_measure_sandwich S hS ht).1
  linarith

/-- Private real lower bound: volume is at most the scaled count plus charts. -/
private theorem count_lower_le {n d numMaps : ℕ} (S : Set (Fin n → ℝ))
    (hS : Bornology.IsBounded S)
    (maps : Fin numMaps → (↥(unitCube d) → (Fin n → ℝ)))
    (hCover : frontier S ⊆ ⋃ i, Set.range (maps i)) {t : ℝ} (ht : 0 < t)
    (hFinMaps : ∀ i, (integerCubeSet (maps i) t).Finite) :
    (MeasureTheory.volume S).toReal * t ^ n ≤
      (Nat.card {x : Fin n → ℤ | (fun i => (x i : ℝ) / t) ∈ S} : ℝ) +
        ∑ i, (Nat.card (integerCubeSet (maps i) t) : ℝ) := by
  have hfinOuter : (outerCubeSet S t).Finite := finite_outerCubeSet S hS ht
  have hfinCount : {x : Fin n → ℤ | (fun i => (x i : ℝ) / t) ∈ S}.Finite :=
    hfinOuter.subset (count_subset_outerCubeSet S t)
  have hInnerR : (Nat.card (innerCubeSet S t) : ℝ) ≤
      (Nat.card {x : Fin n → ℤ | (fun i => (x i : ℝ) / t) ∈ S} : ℝ) := by
    have h := Set.ncard_le_ncard (innerCubeSet_subset_count S t) hfinCount
    simp only [← Nat.card_coe_set_eq] at h
    exact_mod_cast h
  have hCardR : (Nat.card (outerCubeSet S t) : ℝ) ≤
      (Nat.card (innerCubeSet S t) : ℝ) +
        ∑ i, (Nat.card (integerCubeSet (maps i) t) : ℝ) := by
    exact_mod_cast
      card_outer_le_card_inner_add_sum S maps hCover hfinOuter hFinMaps
  have hVolLe : (MeasureTheory.volume S).toReal * t ^ n ≤
      (Nat.card (outerCubeSet S t) : ℝ) :=
    (cube_measure_sandwich S hS ht).2
  linarith

/-- **Integer points of a dilate.** Let $S \subseteq \mathbb{R}^n$ and $t > 0$. Viewing an
integer vector as a real vector gives a bijection from the set of $x \in \mathbb{Z}^n$ with
$x / t \in S$ onto the lattice point set $tS \cap \mathbb{Z}^n$. -/
noncomputable def rawSubtypeEquivCanonicalPointSet {n : ℕ}
    (S : Set (Fin n → ℝ)) {t : ℝ} (ht : 0 < t) :
    {x : Fin n → ℤ | (fun i => (x i : ℝ) / t) ∈ S} ≃
      ↥(LatticePointEnumerator.latticePointSet n S t) :=
  Equiv.ofBijective
    (fun x => ⟨fun i => ((x.val i : ℤ) : ℝ), by
      have htne : t ≠ 0 := ht.ne'
      have hmemDil : (fun i => ((x.val i : ℤ) : ℝ)) ∈ t • S :=
        ⟨(fun i => ((x.val i : ℤ) : ℝ) / t), x.property, by
          funext i
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_div_cancel₀ _ htne⟩
      have hmemLat : (fun i => ((x.val i : ℤ) : ℝ)) ∈
          LatticePointEnumerator.stdLattice n := by
        show _ ∈ LatticePointEnumerator.stdLattice n
        rw [LatticePointEnumerator.mem_stdLattice_iff]
        exact fun i => ⟨x.val i, rfl⟩
      exact ⟨hmemDil, hmemLat⟩⟩)
    ⟨by
      intro a b hab
      apply Subtype.ext
      funext i
      have h := congrArg Subtype.val hab
      have hi : ((a.val i : ℤ) : ℝ) = ((b.val i : ℤ) : ℝ) := congrFun h i
      exact Int.cast_injective hi,
    by
      intro y
      obtain ⟨hmemDil, hmemLat⟩ := y.property
      have hInt' : ∀ i, ∃ z : ℤ, (z : ℝ) = y.val i := by
        show ∀ i, ∃ z : ℤ, (z : ℝ) = y.val i
        exact LatticePointEnumerator.mem_stdLattice_iff.mp hmemLat
      choose z hz using hInt'
      have htne : t ≠ 0 := ht.ne'
      obtain ⟨s, hsS, hsEq⟩ := hmemDil
      have hmem : (fun i => ((z i : ℤ) : ℝ) / t) ∈ S := by
        have hEq : (fun i => ((z i : ℤ) : ℝ) / t) = s := by
          funext i
          have hyi : y.val i = t * s i := by
            have h := congrFun hsEq i
            simp only [Pi.smul_apply, smul_eq_mul] at h
            rw [h]
          rw [hz i, hyi]
          field_simp
        rw [hEq]
        exact hsS
      refine ⟨⟨z, hmem⟩, ?_⟩
      apply Subtype.ext
      funext i
      change ((z i : ℤ) : ℝ) = y.val i
      exact hz i⟩

/-- **Integer count of a dilate.** Let $S \subseteq \mathbb{R}^n$ and $t > 0$. The number of
integer vectors $x \in \mathbb{Z}^n$ with $x / t \in S$ equals the lattice enumerator of $S$ at
$t$, the number of points of $\mathbb{Z}^n$ in the dilate $tS$; here an infinite set is counted
as $0$. -/
theorem card_raw_eq_latticeEnumerator {n : ℕ} (S : Set (Fin n → ℝ))
    {t : ℝ} (ht : 0 < t) :
    Nat.card {x : Fin n → ℤ | (fun i => (x i : ℝ) / t) ∈ S} =
      LatticePointEnumerator.latticeEnumerator n S t := by
  unfold LatticePointEnumerator.latticeEnumerator
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (rawSubtypeEquivCanonicalPointSet S ht)

/-- **Lattice-point error bound from boundary charts.** Let $S \subseteq \mathbb{R}^n$ be
bounded, let $f_1, \dots, f_m$ be maps from the unit cube $[0,1]^d$ to $\mathbb{R}^n$ whose
ranges cover the boundary $\partial S$, and let $t > 0$. For each $i$, let $N_i(t)$ be the number
of $v \in \mathbb{Z}^n$ such that $t f_i(y)$ lies in the half-open cube $\prod_j [v_j, v_j + 1)$
for some $y \in [0,1]^d$, and assume each of these sets of $v$ is finite. Then the lattice
enumerator $L_S(t)$, the number of points of $\mathbb{Z}^n$ in $tS$, satisfies
$|L_S(t) - \operatorname{vol}(S)\, t^n| \le N_1(t) + \dots + N_m(t)$, where $\operatorname{vol}$
is Lebesgue (outer) measure. -/
theorem lattice_point_count_error_bound
    {n d numMaps : ℕ} (S : Set (Fin n → ℝ))
    (hS : Bornology.IsBounded S)
    (maps : Fin numMaps → (↥(unitCube d) → (Fin n → ℝ)))
    (hCover : frontier S ⊆ ⋃ i, Set.range (maps i))
    {t : ℝ} (ht : 0 < t)
    (hFinMaps : ∀ i, (integerCubeSet (maps i) t).Finite) :
    ‖(LatticePointEnumerator.latticeEnumerator n S t : ℝ) -
      (MeasureTheory.volume S).toReal * t ^ n‖ ≤
      ∑ i, (Nat.card (integerCubeSet (maps i) t) : ℝ) := by
  have hCard : (LatticePointEnumerator.latticeEnumerator n S t : ℝ) =
      (Nat.card {x : Fin n → ℤ | (fun i => (x i : ℝ) / t) ∈ S} : ℝ) := by
    rw [card_raw_eq_latticeEnumerator S ht]
  rw [hCard]
  have hUpper := count_upper_le S hS maps hCover ht hFinMaps
  have hLower := count_lower_le S hS maps hCover ht hFinMaps
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **Lattice-point count of a dilate with boundary error.** Let $S \subseteq \mathbb{R}^n$ be
bounded, and suppose its boundary $\partial S$ is $(n-1)$-Lipschitz parametrizable: it is the
union of the ranges of finitely many Lipschitz maps from the unit cube $[0,1]^{n-1}$, where
$n - 1$ is read as $0$ when $n = 0$. Then there is a real constant $C$ such that for all
sufficiently large real $t$, the lattice enumerator $L_S(t)$, the number of points of
$\mathbb{Z}^n$ in $tS$, satisfies $|L_S(t) - \operatorname{vol}(S)\, t^n| \le C\, t^{n-1}$, where
$\operatorname{vol}$ is Lebesgue (outer) measure. -/
theorem lattice_point_count_asymptotics
    {n : ℕ} (S : Set (Fin n → ℝ))
    (hS : Bornology.IsBounded S)
    (hS_bdry : IsLipschitzParametrizable (n - 1) (frontier S)) :
    ∃ C : ℝ, ∀ᶠ t in Filter.atTop,
      ‖(LatticePointEnumerator.latticeEnumerator n S t : ℝ) -
        (MeasureTheory.volume S).toReal * t ^ n‖ ≤ C * t ^ (n - 1) := by
  obtain ⟨numMaps, maps, hLip, hEq⟩ := hS_bdry
  have hCover : frontier S ⊆ ⋃ i, Set.range (maps i) := hEq.le
  have cube_bounds : ∀ i : Fin numMaps, ∃ Ci : ℝ, 0 < Ci ∧ ∀ t : ℝ, 1 ≤ t →
      (Nat.card (integerCubeSet (maps i) t) : ℝ) ≤ Ci * t ^ (n - 1) := by
    intro i
    obtain ⟨Ki, hKi⟩ := hLip i
    exact exists_cubeCount_le_const_mul_pow (maps i) Ki hKi
  choose Cs _hCpos hCs using cube_bounds
  refine ⟨∑ i, Cs i, ?_⟩
  apply Filter.eventually_atTop.mpr
  refine ⟨1, fun t ht => ?_⟩
  have ht_pos : 0 < t := by linarith
  have hFinMaps : ∀ i, (integerCubeSet (maps i) t).Finite := by
    intro i
    obtain ⟨Ki, hKi⟩ := hLip i
    exact finite_integerCubeSet (maps i) Ki hKi t ht
  calc ‖(LatticePointEnumerator.latticeEnumerator n S t : ℝ) -
          (MeasureTheory.volume S).toReal * t ^ n‖
        ≤ ∑ i, (Nat.card (integerCubeSet (maps i) t) : ℝ) :=
          lattice_point_count_error_bound S hS maps hCover ht_pos hFinMaps
      _ ≤ ∑ i, Cs i * t ^ (n - 1) :=
          Finset.sum_le_sum fun i _ => hCs i t ht
      _ = (∑ i, Cs i) * t ^ (n - 1) := by rw [Finset.sum_mul]

end LatticePointAsymptotics

namespace MetaMathlibExt

/-- **Gauss's bound for lattice points in a disc.** There is a constant $C$ such that for every
real $x \ge 1$, the number $N(x)$ of integer pairs $(a, b)$ with $a^2 + b^2 \le x$ satisfies
$|N(x) - \pi x| \le C \sqrt{x}$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Theorem 20 (`jis-2024-24.2.5-thm-20`). -/
public theorem gauss_circle_asymptotic :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(Nat.card {p : ℤ × ℤ // ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ x} : ℝ) -
          Real.pi * x| ≤ C * Real.sqrt x := by
  refine ⟨8 * Real.pi, fun x hx => ?_⟩
  let r := Real.sqrt x
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr hx
  have hr_sq : r ^ 2 = x := Real.sq_sqrt hx₀
  let e := Complex.measurableEquivPi
  let D (t : ℝ) := e.symm ⁻¹' Metric.closedBall (0 : ℂ) t
  let corner (v : Fin 2 → ℤ) (i : Fin 2) : ℝ := (v i : ℝ)
  let Z : Set (Fin 2 → ℤ) := {v | corner v ∈ D r}
  have mem_disc (y : Fin 2 → ℝ) (t : ℝ) : y ∈ D t ↔ ‖e.symm y‖ ≤ t := by
    simp only [D, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  have re_coord (y : Fin 2 → ℝ) : (e.symm y).re = y 0 := by
    simp [e]
  have im_coord (y : Fin 2 → ℝ) : (e.symm y).im = y 1 := by
    simp [e]
  have disc_bounded (t : ℝ) : Bornology.IsBounded (D t) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max t 0, fun y hy => ?_⟩
    have hyn := ((mem_disc y t).mp hy).trans (le_max_left t 0)
    refine (pi_norm_le_iff_of_nonneg (le_max_right t 0)).mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [Real.norm_eq_abs, ← re_coord y]
      exact (Complex.abs_re_le_norm _).trans hyn
    · rw [Real.norm_eq_abs, ← im_coord y]
      exact (Complex.abs_im_le_norm _).trans hyn
  have disc_area (t : ℝ) (ht : 0 ≤ t) : (MeasureTheory.volume (D t)).toReal = Real.pi * t ^ 2 := by
    change (MeasureTheory.volume (e.symm ⁻¹' Metric.closedBall (0 : ℂ) t)).toReal = _
    rw [Complex.volume_preserving_equiv_pi.symm.measure_preimage_equiv,
      Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht]
    simp [mul_comm]
  have cube_dist (v : Fin 2 → ℤ) (y : Fin 2 → ℝ) (hy : y ∈ integerUnitCube v) :
      ‖e.symm y - e.symm (corner v)‖ ≤ 2 := by
    have hcoord (i : Fin 2) : |y i - corner v i| ≤ 1 := by
      obtain ⟨hlo, hhi⟩ := mem_integerUnitCube_iff.mp hy i
      change corner v i ≤ y i at hlo
      change y i < corner v i + 1 at hhi
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith
    calc
      _ ≤ |(e.symm y - e.symm (corner v)).re| + |(e.symm y - e.symm (corner v)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 := by
        rw [Complex.sub_re, Complex.sub_im, re_coord, re_coord, im_coord, im_coord]
        linarith [hcoord 0, hcoord 1]
  have card_eq : Nat.card Z =
      Nat.card {p : ℤ × ℤ // ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ x} := by
    refine Nat.card_congr ((finTwoArrowEquiv ℤ).subtypeEquiv fun v => ?_)
    change corner v ∈ D r ↔ _
    rw [mem_disc]
    change ‖e.symm (corner v)‖ ≤ Real.sqrt x ↔ _
    rw [Real.le_sqrt (norm_nonneg _) hx₀, Complex.sq_norm, Complex.normSq_apply, re_coord, im_coord]
    change _ ↔ (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 ≤ x
    simp [corner, pow_two]
  -- Each cube based at a point of the disc lies in the disc of radius `r + 2`.
  have sub_inner : Z ⊆ innerCubeSet (D (r + 2)) 1 := by
    intro v hv
    rw [mem_innerCubeSet_iff]
    intro y hy
    simp only [div_one]
    apply (mem_disc _ _).mpr
    exact (norm_le_norm_add_norm_sub' (e.symm y) (e.symm (corner v))).trans
      (add_le_add ((mem_disc (corner v) r).mp hv) (cube_dist v y hy))
  have fin_inner : (innerCubeSet (D (r + 2)) 1).Finite :=
    (finite_outerCubeSet _ (disc_bounded (r + 2)) zero_lt_one).subset
      (innerCubeSet_subset_outerCubeSet _ _)
  have upper : (Nat.card Z : ℝ) ≤ Real.pi * (r + 2) ^ 2 := by
    have hle := Set.ncard_le_ncard sub_inner fin_inner
    simp only [← Nat.card_coe_set_eq] at hle
    calc
      _ ≤ (Nat.card (innerCubeSet (D (r + 2)) 1) : ℝ) := by exact_mod_cast hle
      _ ≤ _ := by
        simpa only [one_pow, mul_one, disc_area (r + 2) (by linarith : 0 ≤ r + 2)] using
          (cube_measure_sandwich _ (disc_bounded (r + 2)) zero_lt_one).1
  have lower (h : 2 ≤ r) : Real.pi * (r - 2) ^ 2 ≤ (Nat.card Z : ℝ) := by
    -- Each cube that meets the disc of radius `r - 2` has its corner in `D r`.
    have sub_Z : outerCubeSet (D (r - 2)) 1 ⊆ Z := by
      intro v hv
      obtain ⟨y, hy, hyD⟩ := mem_outerCubeSet_iff.mp hv
      simp only [div_one] at hyD
      apply (mem_disc _ _).mpr
      have hle := (norm_le_norm_add_norm_sub (e.symm y) (e.symm (corner v))).trans
        (add_le_add ((mem_disc y (r - 2)).mp hyD) (cube_dist v y hy))
      linarith
    have hle := Set.ncard_le_ncard sub_Z (fin_inner.subset sub_inner)
    simp only [← Nat.card_coe_set_eq] at hle
    calc
      _ ≤ (Nat.card (outerCubeSet (D (r - 2)) 1) : ℝ) := by
        simpa only [one_pow, mul_one, disc_area (r - 2) (sub_nonneg.mpr h)] using
          (cube_measure_sandwich _ (disc_bounded (r - 2)) zero_lt_one).2
      _ ≤ _ := by exact_mod_cast hle
  change |((Nat.card _ : ℕ) : ℝ) - Real.pi * x| ≤ 8 * Real.pi * r
  rw [← card_eq, ← hr_sq, abs_le]
  constructor
  · by_cases h : 2 ≤ r
    · have hpoly : r ^ 2 - 8 * r ≤ (r - 2) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hpoly Real.pi_pos.le
      linarith [lower h]
    · have hpoly : r ^ 2 ≤ 8 * r := by
        have hmul := mul_le_mul_of_nonneg_right (show r ≤ 8 by linarith) (by linarith : 0 ≤ r)
        simpa [pow_two] using hmul
      have := mul_le_mul_of_nonneg_left hpoly Real.pi_pos.le
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.card Z)]
  · have hpoly : (r + 2) ^ 2 ≤ r ^ 2 + 8 * r := by nlinarith
    have := mul_le_mul_of_nonneg_left hpoly Real.pi_pos.le
    linarith

end MetaMathlibExt
