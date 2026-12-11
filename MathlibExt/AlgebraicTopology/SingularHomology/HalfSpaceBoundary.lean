/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Homotopy.Equiv
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExcision
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExactness
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerHomotopy
import Mathlib.Topology.MetricSpace.HausdorffDistance
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.PairSequenceExact
import MathlibExt.Topology.Homeomorph.Set

/-!
# Vanishing of local homology at a boundary point of a topological half-space chart

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  pp. 252–253, opening of “Other Forms of Duality.” Page numbers here are printed pages.
-/

public noncomputable section

open CategoryTheory Limits Set Topology Metric ContinuousMap

universe u

namespace AlgebraicTopology.HalfSpaceBoundary

variable {n : ℕ} [NeZero n]

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private local instance : MetricSpace (EuclideanHalfSpace n) :=
  inferInstanceAs (MetricSpace {y : E n // 0 ≤ y 0})

private abbrev direction (n : ℕ) [NeZero n] : E n := EuclideanSpace.single 0 1

-- Choose the displacement continuously even when the chart image is not convex.
private def step {U : Set (EuclideanHalfSpace n)} (y : U) : ℝ := by
  classical exact if Uᶜ.Nonempty then infDist y.val Uᶜ / 2 else 1

private lemma continuous_step (U : Set (EuclideanHalfSpace n)) : Continuous (step (U := U)) := by
  classical
  unfold step
  by_cases h : Uᶜ.Nonempty
  · simpa only [h, ↓reduceIte] using
      (show Continuous (fun y : U => infDist y.val Uᶜ / 2) from
        ((continuous_infDist_pt Uᶜ).comp continuous_subtype_val).div_const _)
  · simp only [h, ↓reduceIte]; exact continuous_const

private lemma step_pos {U : Set (EuclideanHalfSpace n)} (ho : IsOpen U) (y : U) : 0 < step y := by
  classical
  by_cases h : Uᶜ.Nonempty <;> simp only [step, h, ↓reduceIte]
  · exact half_pos ((ho.isClosed_compl.notMem_iff_infDist_pos h).mp (not_not_intro y.property))
  · exact zero_lt_one

private def shift (z : EuclideanHalfSpace n) (a : ℝ) (ha : 0 ≤ a) : EuclideanHalfSpace n :=
  ⟨z.val + a • direction n, by
    change 0 ≤ z.val 0 + a * (direction n) 0
    simpa [direction, PiLp.single_apply] using add_nonneg z.property ha⟩

private lemma shift_height (z : EuclideanHalfSpace n) (a : ℝ) (ha : 0 ≤ a) :
    (shift z a ha).val 0 = z.val 0 + a := by simp [shift, direction]

private lemma shift_dist (z : EuclideanHalfSpace n) (a : ℝ) (ha : 0 ≤ a) :
    dist z (shift z a ha) = a := by
  change dist z.val (z.val + a • direction n) = a
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg ha]
  simp [direction, EuclideanSpace.single, PiLp.norm_single]

private def move {U : Set (EuclideanHalfSpace n)} (ho : IsOpen U)
    (t : unitInterval) (y : U) : U := by
  let a := t.val * step y
  let ha := mul_nonneg t.property.1 (step_pos ho y).le
  refine ⟨shift y.val a ha, ?_⟩
  by_contra h
  have hn : Uᶜ.Nonempty := ⟨_, h⟩
  have hpos := step_pos ho y
  have hle := infDist_le_dist_of_mem (x := y.val) (show shift y.val a ha ∈ Uᶜ from h)
  rw [shift_dist] at hle
  have ha' : a ≤ step y := mul_le_of_le_one_left hpos.le t.property.2
  simp only [step, hn, ↓reduceIte] at ha' hpos
  linarith

private lemma move_zero {U : Set (EuclideanHalfSpace n)} (ho : IsOpen U) (y : U) :
    move ho 0 y = y := by apply Subtype.ext; apply EuclideanHalfSpace.ext; simp [move, shift]

private lemma continuous_move {U : Set (EuclideanHalfSpace n)} (ho : IsOpen U) :
    Continuous (fun p : unitInterval × U => move ho p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).add
    (((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_step U).comp continuous_snd)).smul continuous_const)

private lemma move_positive {U : Set (EuclideanHalfSpace n)} (ho : IsOpen U) {t : unitInterval}
    (ht : 0 < t.val) (y : U) : 0 < (move ho t y).val.val 0 := by
  change 0 < (shift y.val (t.val * step y) (mul_nonneg t.property.1 (step_pos ho y).le)).val 0
  rw [shift_height]; exact add_pos_of_nonneg_of_pos y.val.property (mul_pos ht (step_pos ho y))

/-- **Removing a subset of the flat face of a half-space chart.**
Let $U$ be open in the Euclidean half-space of positive dimension, and let $A$ lie on its
zero-coordinate face. The inclusion $U\setminus A\to U$ is a homotopy equivalence. The set
$A$ need not be closed, and $U$ need not be convex or connected.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 252–253, for vanishing of the top integral local homology at a
boundary point. The equivalence for arbitrary face subsets in open patches is derived here. -/
def complementEquiv {U : Set (EuclideanHalfSpace n)} (ho : IsOpen U)
    (A : Set (EuclideanHalfSpace n)) (hA : ∀ z ∈ A, z.val 0 = 0) :
    ContinuousMap.HomotopyEquiv ↥(Aᶜ ∩ U) U := by
  let i : C(↥(Aᶜ ∩ U), U) := ⟨fun z => ⟨z.val, z.property.2⟩, continuous_subtype_val.subtype_mk _⟩
  have outside (t : unitInterval) (ht : 0 < t.val) (y : U) : (move ho t y).val ∉ A :=
    fun h => (move_positive ho ht y).ne' (hA _ h)
  let f : C(U, ↥(Aᶜ ∩ U)) := ⟨fun y => ⟨(move ho 1 y).val, outside 1 zero_lt_one y,
    (move ho 1 y).property⟩, ((continuous_subtype_val.comp (continuous_move ho)).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine { toFun := i, invFun := f, left_inv := ⟨?_⟩, right_inv := ⟨?_⟩ }
  · refine {
      toFun := fun p => ⟨(move ho (unitInterval.symm p.1) (i p.2)).val, ?_,
        (move ho (unitInterval.symm p.1) (i p.2)).property⟩
      continuous_toFun := ((continuous_subtype_val.comp (continuous_move ho)).comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (i.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by simp [f, i])
      map_one_left := fun z => Subtype.ext (by simp [move_zero, i]) }
    by_cases hh : unitInterval.symm p.1 = 0
    · rw [hh, move_zero]; exact p.2.property.1
    · exact outside _ (unitInterval.pos_iff_ne_zero.mpr hh) _
  · exact {
      toFun := fun p => move ho (unitInterval.symm p.1) p.2
      continuous_toFun := (continuous_move ho).comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun y => Subtype.ext (by simp [i, f])
      map_one_left := fun y => by simp [move_zero] }

lemma complementEquiv_apply {U : Set (EuclideanHalfSpace n)} (ho : IsOpen U)
    (A : Set (EuclideanHalfSpace n)) (hA : ∀ z ∈ A, z.val 0 = 0) (z : ↥(Aᶜ ∩ U)) :
    (complementEquiv ho A hA z).val = z.val := by rfl

variable {X : TopCat.{u}}

private def chartComplement {B : Set X} (e : OpenPartialHomeomorph X (EuclideanHalfSpace n))
    (hB : B ⊆ e.source) : ↥(Bᶜ ∩ e.source) ≃ₜ ↥((e '' B)ᶜ ∩ e.target) :=
  e.toHomeomorphSourceTarget.inter fun z => by
    change z.val ∉ B ↔ e z.val ∉ e '' B
    apply not_congr
    exact ⟨mem_image_of_mem _, fun ⟨w, hw, eq⟩ => (e.injOn (hB hw) z.property eq) ▸ hw⟩

private def chartEquiv {B : Set X} (e : OpenPartialHomeomorph X (EuclideanHalfSpace n))
    (hB : B ⊆ e.source) (hface : ∀ x ∈ B, (e x).val 0 = 0) :
    ContinuousMap.HomotopyEquiv ↥(Bᶜ ∩ e.source) e.source :=
  ((chartComplement e hB).toHomotopyEquiv.trans
    (complementEquiv e.open_target (e '' B) (by rintro _ ⟨x, hx, rfl⟩; exact hface x hx))).trans
      e.toHomeomorphSourceTarget.symm.toHomotopyEquiv

private lemma chartEquiv_incl {B : Set X} (e : OpenPartialHomeomorph X (EuclideanHalfSpace n))
    (hB : B ⊆ e.source) (hface : ∀ x ∈ B, (e x).val 0 = 0) (z : ↥(Bᶜ ∩ e.source)) :
    (chartEquiv e hB hface z).val = z.val := by
  let t := chartComplement e hB z
  have hf : ∀ y ∈ e '' B, y.val 0 = 0 := by rintro _ ⟨x, hx, rfl⟩; exact hface x hx
  change e.symm (complementEquiv e.open_target (e '' B) hf t).val = z.val
  rw [complementEquiv_apply]
  exact e.left_inv z.property.2

/-- **Homology supported on a closed subset of a boundary chart face.**
Let $B$ be closed in $X$ and contained in the domain of a topological chart to the Euclidean
half-space of positive dimension. If every point of $B$ has zero normal coordinate in the
chart, then $H_i(X,X\setminus B;G)=0$ for every integer $i$ and every abelian group $G$.
The chart need only cover $B$; no global manifold structure is assumed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 253, before Proposition 3.42, for top-degree integral local homology
at a boundary point of a manifold. The closed-subset, all-degree and coefficient extensions
are derived here. -/
theorem isZero_face_support {B : Set X} (hc : IsClosed B)
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace n)) (hB : B ⊆ e.source)
    (hface : ∀ x ∈ B, (e x).val 0 = 0) (G : AddCommGrpCat.{u}) (i : ℤ) :
    IsZero ((relativeSingularHomologyIntFunctor _ G i).obj (TopPair.ofSubset (X := X) Bᶜ)) := by
  let H := singularHomologyIntData AddCommGrpCat.{u} G
  let P := TopPair.excisionSource X Bᶜ e.source
  have he : TopCat.ofHom (X := P.snd) (Y := P.fst) (chartEquiv e hB hface).toFun = P.map := by
    apply TopCat.hom_ext; apply ContinuousMap.ext; intro z
    exact Subtype.ext (chartEquiv_incl e hB hface z)
  have hz := TopPair.HomologyTheoryData.IsExact.isZero_relative_of_homotopyEquiv
    H i P (chartEquiv e hB hface) he
  let f := TopPair.excisionHom X Bᶜ e.source
  have hcl : closure e.sourceᶜ ⊆ interior Bᶜ := by
    rw [e.open_source.isClosed_compl.closure_eq, hc.isOpen_compl.interior_eq]
    exact compl_subset_compl.mpr hB
  have : IsIso ((H.Hₚ i).map f) := Eq.mp
    (congrArg (fun U : Set X => IsIso ((H.Hₚ i).map (TopPair.excisionHom X Bᶜ U)))
      (compl_compl e.source))
    (TopPair.HomologyTheoryData.IsExcisive.isIso_map_excision_compl H i X Bᶜ e.sourceᶜ hcl)
  exact hz.of_iso (asIso ((H.Hₚ i).map f)).symm

/-- **Local homology at a boundary point.** Suppose that $x$ is a closed point in a space $X$
and that a topological chart at $x$ takes values in an $n$-dimensional Euclidean half-space,
$n\geq1$, with $x$ on its flat face. Then $H_i(X,X\setminus\{x\};G)=0$ for every $i\geq0$
and all abelian coefficient groups $G$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 253, before Proposition 3.42, for the vanishing in degree $n$ with
integer coefficients on a manifold. The all-degree and abelian-coefficient form is derived here. -/
theorem isZero_local_of_face (e : OpenPartialHomeomorph X (EuclideanHalfSpace n)) {x : X}
    (hc : IsClosed ({x} : Set X)) (hx : x ∈ e.source) (hf : (e x).val 0 = 0)
    (G : AddCommGrpCat.{u}) (i : ℕ) : IsZero ((relativeSingularHomologyFunctor _ G i).obj
      (TopPair.ofSubset (X := X) {x}ᶜ)) :=
  (isZero_face_support hc e (singleton_subset_iff.mpr hx) (by rintro _ rfl; exact hf) G i).of_iso
    ((relativeSingularHomologyNatToIntIso _ G i).app _).symm

end AlgebraicTopology.HalfSpaceBoundary
