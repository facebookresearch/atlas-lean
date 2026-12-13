/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Analysis.Normed.Lp.PiLp
public import MathlibExt.Topology.Category.TopCat.PushoutOpenComplement
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.PartialHomeomorph.Basic

/-!
# Classical cell charts from a disk-attachment square

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Chapter 0, pp. 5–7, for attaching cells and their characteristic maps.
-/

public noncomputable section

open CategoryTheory Limits Topology Metric Set Function

namespace TopCat.CellAttachmentChart

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

-- Change the norm used on the parameter space, carrying both balls and their boundaries.
theorem exists_round_chart (d : ℕ) : ∃ H : (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d),
    H '' Metric.ball 0 1 = Metric.ball 0 1 ∧ H '' closedBall 0 1 = closedBall 0 1 ∧
    H '' Metric.sphere 0 1 = Metric.sphere 0 1 := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  let e := L.toHomeomorph
  let S := e '' Metric.ball 0 1
  have hs : IsOpen S := e.isOpenMap _ isOpen_ball
  have hc : Convex ℝ S := (convex_ball (0 : V d) 1).linear_image L.toLinearMap
  have hn : (interior S).Nonempty := by
    rw [hs.interior_eq]; exact (nonempty_ball.mpr zero_lt_one).image _
  have hb : Bornology.IsBounded S :=
    L.toContinuousLinearMap.lipschitzWith.isBounded_image isBounded_ball
  obtain ⟨g, ho, hd, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hn hb
  refine ⟨e.trans g, (image_image g e _).symm.trans ?_, (image_image g e _).symm.trans ?_,
    (image_image g e _).symm.trans ?_⟩
  · simpa only [hs.interior_eq] using ho
  · rw [← closure_ball (0 : V d) one_ne_zero, e.image_closure]; exact hd
  · rw [← frontier_ball (0 : V d) one_ne_zero, e.image_frontier]; exact hf

private lemma image_mem_iff {X Y : Type*} {f : X → Y} (hf : Injective f) {s : Set X} {t : Set Y}
    (h : f '' s = t) (x : X) : x ∈ s ↔ f x ∈ t := h ▸ (hf.mem_set_image).symm

-- Retain f on the *closed* disk while using its homeomorphic restriction on the open cell.
private def fromChart {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Nonempty A] {s : Set A} {t : Set B} (f : A → B) (e : s ≃ₜ t)
    (he : ∀ x : s, f x = (e x).val) : PartialHomeomorph A B := by
  have h : MapsTo f s t := fun x hx => (he ⟨x, hx⟩).symm ▸ (e ⟨x, hx⟩).property
  have eq : h.restrict f s t = e := funext fun x => Subtype.ext (he x)
  have hb : BijOn f s t := ⟨h, h.restrict_inj.mp (eq.symm ▸ e.injective),
    h.restrict_surjective_iff.mp (eq.symm ▸ e.surjective)⟩
  let p := hb.toPartialEquiv f s t
  apply PartialHomeomorph.ofIsHomeomorphToEquiv p
  change IsHomeomorph (h.restrict f s t)
  rw [eq]; exact e.isHomeomorph

private lemma boundaryRange (d : ℕ) (x : TopCat.disk.{0} d) :
    x ∈ range (TopCat.diskBoundaryInclusion d) ↔ ‖x.down.val‖ = 1 := by
  constructor
  · rintro ⟨y, rfl⟩; exact mem_sphere_zero_iff_norm.mp y.down.property
  · intro hx; exact ⟨ULift.up ⟨x.down.val, mem_sphere_zero_iff_norm.mpr hx⟩, rfl⟩

/-- **A characteristic chart from a single disk attachment.**
Suppose $Y$ is obtained by attaching a closed $d$-disk to $X$ along its boundary and the
image of $X$ is closed in $Y$. Embed $Y$ in a space $Z$. There is a characteristic map on
the closed unit ball of the maximum norm on $\mathbb R^d$, homeomorphic on the open ball
onto the embedded complement of the image of $X$. Its boundary maps into the embedded image
of $X$, and its entire closed ball maps into the embedded copy of $Y$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, pp. 5–7, for the characteristic maps of cell attachments.
The transport from a Euclidean-disk pushout to maximum-norm parameters is derived here. -/
theorem exists_chart {X Y Z : TopCat.{0}} (d : ℕ) {a : TopCat.diskBoundary d ⟶ X} {r : X ⟶ Y}
    {c : TopCat.disk d ⟶ Y} (sq : IsPushout a (TopCat.diskBoundaryInclusion d) r c)
    (hr : IsClosed (range r)) (j : Y ⟶ Z) (hj : IsEmbedding j) :
    ∃ e : PartialEquiv (Fin d → ℝ) Z,
      e.source = Metric.ball 0 1 ∧ e.target = j '' (range r)ᶜ ∧ ContinuousOn e (closedBall 0 1) ∧
      ContinuousOn e.symm e.target ∧ MapsTo e (Metric.sphere 0 1) (j '' range r) ∧
      MapsTo e (closedBall 0 1) (range j) := by
  classical
  let U := (range r)ᶜ
  let i := TopCat.diskBoundaryInclusion.{0} d
  have avoidance (x : TopCat.disk d) : c x ∈ U ↔ x ∉ range i := by
    constructor
    · rintro h ⟨b, rfl⟩; exact h ⟨a b, ConcreteCategory.congr_hom sq.w b⟩
    · intro hx; rintro ⟨y, hy⟩
      exact Types.pushoutCocone_inl_ne_inr_of_notMem_range_of_isColimit
        (sq.map (forget TopCat)).isColimit (z := y) (x := x) hx hy
  have hU : IsHomeomorph (U.restrictPreimage c) :=
    TopCat.isHomeomorph_restrictPreimage_inr_of_isPushout sq hr.isOpen_compl
      (by ext x; exact iff_of_false (fun h => h (mem_range_self x)) id)
      (fun x hx => (avoidance x).mp hx)
  obtain ⟨H, hb, hd, _⟩ := exists_round_chart d
  let ed : closedBall (0 : V d) 1 ≃ₜ TopCat.disk.{0} d :=
    (H.subtype (image_mem_iff H.injective hd)).trans Homeomorph.ulift.symm
  have inside (x : closedBall (0 : V d) 1) : x.val ∈ Metric.ball 0 1 ↔ c (ed x) ∈ U := by
    rw [avoidance, boundaryRange, image_mem_iff H.injective hb, mem_ball_zero_iff]
    have hle := mem_closedBall_zero_iff.mp (ed x).down.property
    change ‖H x.val‖ < 1 ↔ ‖H x.val‖ ≠ 1
    exact lt_iff_le_and_ne.trans (and_iff_right hle)
  let topBall : Metric.ball (0 : V d) 1 ≃ₜ
      {x : closedBall (0 : V d) 1 // x.val ∈ Metric.ball 0 1} :=
    { toFun := fun x => ⟨⟨x.val, ball_subset_closedBall x.property⟩, x.property⟩
      invFun := fun y => ⟨y.val.val, y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let openDisk := topBall.trans (ed.subtype (q := fun x => c x ∈ U) inside)
  let e := openDisk.trans ((hU.homeomorph _).trans (hj.homeomorphImage U))
  let F : closedBall (0 : V d) 1 → Z := fun x => j (c (ed x))
  let f (x : V d) := if h : x ∈ closedBall 0 1 then F ⟨x, h⟩ else F ⟨0, by simp⟩
  have fD (x : closedBall (0 : V d) 1) : f x.val = F x := dite_eq_left x.property
  have fe (x : Metric.ball (0 : V d) 1) : f x.val = (e x).val :=
    fD ⟨x.val, ball_subset_closedBall x.2⟩
  let chart := fromChart f e fe
  refine ⟨chart.toPartialEquiv, rfl, rfl, ?_, chart.continuousOn_symm, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous ((closedBall (0 : V d) 1).domRestrict f)
    rw [show (closedBall (0 : V d) 1).domRestrict f = F from funext fD]
    exact j.hom.continuous.comp (c.hom.continuous.comp ed.continuous)
  · intro x hx; let w : closedBall (0 : V d) 1 := ⟨x, sphere_subset_closedBall hx⟩
    change f x ∈ j '' range r; rw [show f x = F w from fD w]
    apply mem_image_of_mem; apply not_not.mp
    change c (ed w) ∉ U; rw [← inside]
    exact fun hh => (mem_ball_zero_iff.mp hh).ne (mem_sphere_zero_iff_norm.mp hx)
  · intro x hx; change f x ∈ range j; rw [show f x = F ⟨x, hx⟩ from fD ⟨x, hx⟩]
    exact mem_range_self _

end TopCat.CellAttachmentChart
