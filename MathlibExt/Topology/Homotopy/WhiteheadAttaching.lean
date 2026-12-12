/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sphere.DiskBoundaryQuotient
public import Mathlib.Topology.Homotopy.HSpaces
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Homotopy.Contractible
import MathlibExt.Topology.Homotopy.DiskCylinderRetraction
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The Whitehead attaching map and extension across a product of spheres

We use the one-point compactifications of two nonzero finite-dimensional real vector spaces
as pointed spheres. Their product is obtained from the two coordinate axes by attaching the
product of the unit disks. The boundary of that product is the unit sphere for the maximum
norm. All maps and all extension equations below are in the ordinary topology.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Example 4.52, especially p. 381, and §4.2, Exercise 37, p. 392.
-/

public noncomputable section
open Set Function Topology Metric AlgebraicTopology ContinuousMap
open scoped unitInterval OnePoint
namespace Whitehead

local notation "Disk " V:arg => Subtype (Membership.mem (closedBall (0 : V) 1))
abbrev Rim (E : Type*) [NormedAddCommGroup E] := {z : Disk E // ‖z.val‖ = 1}

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- Use the existing radial disk quotient; no sphere homeomorphism is chosen here.
private def collapse (v : Disk E) : OnePoint E := diskBoundaryQuotientOnePoint E (Quotient.mk _ v)
private lemma quotient_collapse : IsQuotientMap (collapse (E := E)) :=
  (diskBoundaryQuotientOnePoint E).isQuotientMap.comp isQuotientMap_quotient_mk'
private lemma collapse_eq {v w : Disk E} : collapse v = collapse w ↔
    v = w ∨ ‖v.val‖ = 1 ∧ ‖w.val‖ = 1 := by
  change diskBoundaryQuotientOnePoint E _ = diskBoundaryQuotientOnePoint E _ ↔ _
  rw [(diskBoundaryQuotientOnePoint E).injective.eq_iff]; exact Quotient.eq
private lemma collapse_rim {v : Disk E} (h : ‖v.val‖ = 1) : collapse v = ∞ :=
  diskBoundaryQuotientOnePoint_boundary E v h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] in
private lemma le_fst (v : Disk (E × F)) : ‖v.val.1‖ ≤ 1 :=
  (le_max_left ..).trans (mem_closedBall_zero_iff.mp v.2)
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] in
private lemma le_snd (v : Disk (E × F)) : ‖v.val.2‖ ≤ 1 :=
  (le_max_right ..).trans (mem_closedBall_zero_iff.mp v.2)
private def fstD (v : Disk (E × F)) : Disk E := ⟨v.val.1, mem_closedBall_zero_iff.mpr (le_fst v)⟩
private def sndD (v : Disk (E × F)) : Disk F := ⟨v.val.2, mem_closedBall_zero_iff.mpr (le_snd v)⟩
private def pairD (e : Disk E) (d : Disk F) : Disk (E × F) := ⟨(e.val, d.val),
  mem_closedBall_zero_iff.mpr (max_le (mem_closedBall_zero_iff.mp e.2)
    (mem_closedBall_zero_iff.mp d.2))⟩
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] in
private lemma rim_cases (v : Rim (E × F)) : ‖v.val.val.1‖ = 1 ∨ ‖v.val.val.2‖ = 1 := by
  have h : max ‖v.val.val.1‖ ‖v.val.val.2‖ = 1 := v.property
  rcases le_total ‖v.val.val.1‖ ‖v.val.val.2‖ with he | he
  · exact Or.inr ((max_eq_right he).symm.trans h)
  · exact Or.inl ((max_eq_left he).symm.trans h)

/-- **The product cell of two pointed spheres.** Let $E,F$ be nonzero finite-dimensional
real normed spaces. In each closed unit disk collapse its boundary to infinity in the
one-point compactification. The product characteristic map sends $(v,w)$ to the two
collapse coordinates in $E^+\times F^+$. Its domain is the disk in $E\times F$ with
the maximum norm, hence the product of the two disks.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.52, p. 381, for the product cell of the two spheres.
The normed disk coordinates are chosen here. -/
def cell : C(Disk (E × F), OnePoint E × OnePoint F) :=
  ⟨fun v ↦ (collapse (fstD v), collapse (sndD v)), by
    have h₁ : Continuous (fstD (E := E) (F := F)) := by apply Continuous.subtype_mk; fun_prop
    have h₂ : Continuous (sndD (E := E) (F := F)) := by apply Continuous.subtype_mk; fun_prop
    exact (quotient_collapse.continuous.comp h₁).prodMk (quotient_collapse.continuous.comp h₂)⟩

private lemma cell_quotient : IsQuotientMap (cell (E := E) (F := F)) := by
  apply IsQuotientMap.of_surjective_continuous _ cell.continuous
  rintro ⟨x, y⟩
  obtain ⟨v, rfl⟩ := quotient_collapse.surjective x
  obtain ⟨w, rfl⟩ := quotient_collapse.surjective y
  exact ⟨pairD v w, rfl⟩

/-- **The wedge as the axes of a product of pointed spheres.** For spheres presented as
one-point compactifications, the wedge is the subspace of $E^+\times F^+$ consisting of
$(u,\infty)$ and $(\infty,v)$, with common point $(\infty,\infty)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.52, pp. 380–381. -/
abbrev Axes (E F : Type*) := {z : OnePoint E × OnePoint F // z.1 = ∞ ∨ z.2 = ∞}

/-- **The attaching sphere for the Whitehead product.** The unit sphere of the maximum
norm on $E\times F$, regarded as the boundary of its closed disk, maps to the wedge
$E^+\vee F^+$ by collapsing the boundary in each factor. On the first disk times the
second boundary it retains the first coordinate, and on the first boundary times the
second disk it retains the second. At their intersection the value is the wedge point.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.52, p. 381 (attaching map of the product cell).
The two explicit face formulas use the chosen disk models. -/
def attach : C(Rim (E × F), Axes E F) := ⟨fun v ↦ ⟨cell v.val, (rim_cases v).imp
  (fun h ↦ collapse_rim (v := fstD v.val) h) (fun h ↦ collapse_rim (v := sndD v.val) h)⟩, by
    apply Continuous.subtype_mk; exact cell.continuous.comp continuous_subtype_val⟩

-- Glue two families over any common parameter space. This same pasting also handles homotopies.
private def glue {T : Type*} [TopologicalSpace T] (f : C(T × OnePoint E, X))
    (g : C(T × OnePoint F, X)) (h : ∀ t, f (t, ∞) = g (t, ∞)) : C(T × Axes E F, X) := by
  classical
  let A : Set (T × Axes E F) := {z | z.2.val.2 = ∞}
  let B : Set (T × Axes E F) := {z | z.2.val.1 = ∞}
  let k (z : T × Axes E F) := if z ∈ A then f (z.1, z.2.val.1) else g (z.1, z.2.val.2)
  have cv := continuous_subtype_val.comp (continuous_snd (X := T) (Y := Axes E F))
  have ha : IsClosed A := isClosed_eq (continuous_snd.comp cv) continuous_const
  have hb : IsClosed B := isClosed_eq (continuous_fst.comp cv) continuous_const
  refine ⟨k, ?_⟩
  rw [← continuousOn_univ, ← show A ∪ B = univ from eq_univ_of_forall (fun z ↦ z.2.property.symm)]
  apply ContinuousOn.union_of_isClosed _ _ ha hb
  · exact (f.continuous.comp (continuous_fst.prodMk cv.fst)).continuousOn.congr
      fun z hz ↦ (ite_eq_left hz : k z = _)
  · apply (g.continuous.comp (continuous_fst.prodMk cv.snd)).continuousOn.congr
    intro z hz; change z.2.val.1 = ∞ at hz; by_cases hh : z ∈ A
    · change z.2.val.2 = ∞ at hh
      change (if _ then _ else _) = g (z.1, z.2.val.2)
      rw [ite_eq_left (show z ∈ A from hh), hz, hh, h]
    · exact ite_eq_right hh

omit [Nontrivial E] [Nontrivial F] in
private lemma glue_left {T : Type*} [TopologicalSpace T] (f : C(T × OnePoint E, X))
    (g : C(T × OnePoint F, X)) (h) (t : T) (v : Axes E F) (hv : v.val.2 = ∞) :
    glue f g h (t, v) = f (t, v.val.1) := by classical exact ite_eq_left hv
omit [Nontrivial E] [Nontrivial F] in
private lemma glue_right {T : Type*} [TopologicalSpace T] (f : C(T × OnePoint E, X))
    (g : C(T × OnePoint F, X)) (h) (t : T) (v : Axes E F) (hv : v.val.1 = ∞) :
    glue f g h (t, v) = g (t, v.val.2) := by
  classical
  by_cases he : v.val.2 = ∞
  · rw [glue_left _ _ _ _ _ he, hv, he, h]
  · exact ite_eq_right he

/-- **The geometric Whitehead product of two based maps.** Given maps $f:E^+\to X$
and $g:F^+\to X$ with the same basepoint value at infinity, their Whitehead representative
on the boundary of the product disk is the product-cell attaching map followed by the
wedge of $f$ and $g$. Its corner, where both input norms are one, maps to the basepoint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.52, p. 381. -/
def bracket (f : C(OnePoint E, X)) (g : C(OnePoint F, X)) (h : f ∞ = g ∞) : C(Rim (E × F), X) :=
  (glue (f.comp .snd) (g.comp .snd) (fun _ : Unit ↦ h)).comp
    ⟨fun v ↦ ((), attach v), continuous_const.prodMk attach.continuous⟩

theorem bracket_first (f : C(OnePoint E, X)) (g : C(OnePoint F, X)) (h)
    (v : Rim (E × F)) (hv : ‖v.val.val.2‖ = 1) : bracket f g h v = f (cell v.val).1 :=
  glue_left _ _ (fun _ ↦ h) () (attach v) (collapse_rim (v := sndD v.val) hv)

theorem bracket_second (f : C(OnePoint E, X)) (g : C(OnePoint F, X)) (h)
    (v : Rim (E × F)) (hv : ‖v.val.val.1‖ = 1) : bracket f g h v = g (cell v.val).2 :=
  glue_right _ _ (fun _ ↦ h) () (attach v) (collapse_rim (v := fstD v.val) hv)

private def boundaryPoint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    Disk E := ⟨(exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)).choose,
  mem_closedBall_zero_iff.mpr (exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)).choose_spec.le⟩
omit [FiniteDimensional ℝ E] in
private lemma boundaryPoint_norm : ‖(boundaryPoint E).val‖ = 1 :=
  (exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)).choose_spec
private lemma collapse_infty (v : Disk E) : collapse v = ∞ ↔ ‖v.val‖ = 1 := by
  refine ⟨fun eq ↦ ?_, collapse_rim⟩
  have r := collapse_eq.mp (eq.trans (collapse_rim (v := boundaryPoint E) boundaryPoint_norm).symm)
  exact r.elim (fun h ↦ h ▸ boundaryPoint_norm) And.left
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] in
private lemma rim_of_first {z : Disk (E × F)} (h : ‖z.val.1‖ = 1) : ‖z.val‖ = 1 :=
  (max_eq_left ((le_snd z).trans h.ge)).trans h
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] in
private lemma rim_of_second {z : Disk (E × F)} (h : ‖z.val.2‖ = 1) : ‖z.val‖ = 1 :=
  (max_eq_right ((le_fst z).trans h.ge)).trans h

private lemma attach_onto : Surjective (attach (E := E) (F := F)) := by
  intro w; obtain ⟨z, hz⟩ := cell_quotient.surjective w.val
  have r : ‖z.val‖ = 1 := by
    rcases w.2 with h | h
    · exact rim_of_first ((collapse_infty (fstD z)).mp ((congrArg Prod.fst hz).trans h))
    · exact rim_of_second ((collapse_infty (sndD z)).mp ((congrArg Prod.snd hz).trans h))
  exact ⟨⟨z, r⟩, Subtype.ext hz⟩

/-- **Gluing the product cell to the wedge of two spheres.** A continuous map on the
coordinate wedge and a continuous map on the product disk determine a unique continuous
map on the product of the two spheres if they agree along the attaching sphere. The
result restricts to the given wedge map and pulls back along the characteristic map to
the given disk map; both equations hold pointwise.

Source: Derived here from the attaching description of the product cell in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.52, p. 381. -/
theorem descend (a : C(Axes E F, X)) (k : C(Disk (E × F), X))
    (agree : ∀ z : Rim (E × F), k z.val = a (attach z)) :
    ∃! u : C(OnePoint E × OnePoint F, X), (∀ z : Axes E F, u z.val = a z) ∧
      ∀ z, u (cell z) = k z := by
  have fac : FactorsThrough k cell := by
    intro v w h
    have sides (hv : ‖v.val‖ = 1) (hw : ‖w.val‖ = 1) : k v = k w :=
      (agree ⟨v, hv⟩).trans ((congrArg a (Subtype.ext h : attach ⟨v, hv⟩ = attach ⟨w, hw⟩)).trans
        (agree ⟨w, hw⟩).symm)
    have hfst : collapse (fstD v) = collapse (fstD w) := congrArg Prod.fst h
    have hsnd : collapse (sndD v) = collapse (sndD w) := congrArg Prod.snd h
    rcases collapse_eq.mp hfst with h₁ | h₁
    · rcases collapse_eq.mp hsnd with h₂ | h₂
      · exact congrArg k (Subtype.ext
          (Prod.ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)))
      · exact sides (rim_of_second h₂.1) (rim_of_second h₂.2)
    · exact sides (rim_of_first h₁.1) (rim_of_first h₁.2)
  let u := cell_quotient.lift k fac
  have ev (z) : u (cell z) = k z := DFunLike.congr_fun (cell_quotient.lift_comp k fac) z
  refine ⟨u, ⟨?_, ev⟩, ?_⟩
  · intro z; obtain ⟨v, rfl⟩ := attach_onto z; exact (ev _).trans (agree v)
  · intro w hw; ext t; obtain ⟨z, rfl⟩ := cell_quotient.surjective t
    exact (hw.2 z).trans (ev z).symm

-- The existing sphere-to-disk HEP turns a boundary nullhomotopy into a strict filler.
private lemma filler_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : C(Rim V, X)) :
    (∃ k : C(Disk V, X), ∀ z : Rim V, k z.val = a z) ↔ a.Nullhomotopic := by
  constructor
  · rintro ⟨k, hk⟩
    have : ContractibleSpace (Disk V) := Metric.contractibleSpace_closedBall zero_le_one
    let i : C(Rim V, Disk V) := ⟨Subtype.val, continuous_subtype_val⟩
    have eq : k.comp i = a := ContinuousMap.ext hk
    rw [← eq]; exact ((id_nullhomotopic (Disk V)).comp_right k).comp_left i
  · rintro ⟨x, ⟨H⟩⟩
    obtain ⟨K, _, hr⟩ := Metric.UnitBallCylinder.sphere_hasHomotopyExtensionProperty V X
      (ContinuousMap.const _ x) H.symm.toContinuousMap H.symm.apply_zero
    exact ⟨⟨fun v ↦ K (1, v), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun z ↦ (hr 1 z).trans (H.symm.apply_one z)⟩

/-- **The Whitehead obstruction to extending two sphere maps over their product.**
Let $f:E^+\to X$ and $g:F^+\to X$ agree at infinity. There is a continuous map on
$E^+\times F^+$ restricting *exactly* to $f$ and $g$ on the two axes if and only if
the Whitehead attaching representative on the product-disk boundary is nullhomotopic.
The nullhomotopy may end at any constant; no connectivity hypothesis on $X$ is needed.

Source: This extension criterion is derived here from the Whitehead product construction
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.52, p. 381 and the disk extension argument on p. 348. -/
theorem extends_iff (f : C(OnePoint E, X)) (g : C(OnePoint F, X)) (h : f ∞ = g ∞) :
    (∃ u : C(OnePoint E × OnePoint F, X), (∀ x, u (x, ∞) = f x) ∧ ∀ y, u (∞, y) = g y) ↔
      (bracket f g h).Nullhomotopic := by
  rw [← filler_iff]; constructor
  · rintro ⟨u, hl, hr⟩; refine ⟨u.comp cell, fun z ↦ ?_⟩
    rcases rim_cases z with hz | hz
    · rw [bracket_second _ _ _ _ hz]; change u (collapse (fstD z.val), collapse (sndD z.val)) = _
      rw [collapse_rim (v := fstD z.val) hz]; exact hr _
    · rw [bracket_first _ _ _ _ hz]; change u (collapse (fstD z.val), collapse (sndD z.val)) = _
      rw [collapse_rim (v := sndD z.val) hz]; exact hl _
  · rintro ⟨k, hk⟩
    let a : C(Axes E F, X) := (glue (f.comp .snd) (g.comp .snd) (fun _ : Unit ↦ h)).comp
      ⟨fun v ↦ ((), v), continuous_const.prodMk continuous_id⟩
    obtain ⟨u, hu, _⟩ := descend a k hk
    exact ⟨u, fun x ↦ (hu.1 ⟨(x, ∞), Or.inr rfl⟩).trans
      (glue_left _ _ (fun _ : Unit ↦ h) () _ rfl), fun y ↦ (hu.1 ⟨(∞, y), Or.inl rfl⟩).trans
      (glue_right _ _ (fun _ : Unit ↦ h) () _ rfl)⟩

/-- **Based form of the Whitehead extension obstruction.** Fix any marked point $s$ on
the boundary of the product disk. The Whitehead representative is freely nullhomotopic
if and only if it is homotopic to the constant at its value at $s$, fixing $s$ throughout.
In particular a corner point may be used, where the value is the common basepoint of
the two input maps. No simple-connectivity condition on the target is imposed.

Source: Derived here from the product-cell construction in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.52, p. 381, and the single-cell extension argument on p. 348. -/
theorem null_iff_relative (f : C(OnePoint E, X)) (g : C(OnePoint F, X)) (h : f ∞ = g ∞)
    (s : Rim (E × F)) : (bracket f g h).Nullhomotopic ↔
      (bracket f g h).HomotopicRel (.const _ (bracket f g h s)) {s} := by
  let a := bracket f g h
  constructor
  · intro hn; obtain ⟨k, hk⟩ := (filler_iff a).mpr hn
    let seg (z : I × Rim (E × F)) : Disk (E × F) :=
      ⟨AffineMap.lineMap z.2.val.val s.val.val z.1.val,
        (convex_closedBall _ _).lineMap_mem z.2.val.property s.val.property z.1.property⟩
    have c : Continuous seg := by
      apply Continuous.subtype_mk; simp only [AffineMap.lineMap_apply_module]; fun_prop
    refine ⟨{ toFun := k ∘ seg, continuous_toFun := k.continuous.comp c,
              map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro z; exact (congrArg k (Subtype.ext (AffineMap.lineMap_apply_zero ..))).trans (hk z)
    · intro z; exact (congrArg k (Subtype.ext (AffineMap.lineMap_apply_one ..))).trans (hk s)
    · intro t z hz; obtain rfl : z = s := hz
      have eq : seg (t, z) = z.val := Subtype.ext (by
        change AffineMap.lineMap z.val.val z.val.val t.val = _; simp)
      exact (congrArg k eq).trans (hk z)
  · intro hn; exact ⟨a s, hn.homotopic⟩

/-- **Based homotopies preserve the Whitehead representative.** Suppose the two sphere
maps are deformed through maps fixing infinity at their common value. The corresponding
maps on the boundary of the product disk are homotopic, fixing the entire corner where
both disk coordinates have norm one, not merely a single marked point.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.52, p. 381, for invariance on based homotopy classes.
The corner-relative formulation is derived here. -/
def bracketHomotopy {f f' : C(OnePoint E, X)} {g g' : C(OnePoint F, X)} (h : f ∞ = g ∞)
    (h' : f' ∞ = g' ∞) (P : f.HomotopyRel f' {∞}) (Q : g.HomotopyRel g' {∞}) :
    (bracket f g h).HomotopyRel (bracket f' g' h')
      {v | ‖v.val.val.1‖ = 1 ∧ ‖v.val.val.2‖ = 1} := by
  have c (t : I) : P (t, ∞) = Q (t, ∞) :=
    (P.eq_fst t rfl).trans (h.trans (Q.eq_fst t rfl).symm)
  let k := glue P.toContinuousMap Q.toContinuousMap c
  have l (t : I) (v : Rim (E × F)) (hv : ‖v.val.val.2‖ = 1) :
      k (t, attach v) = P (t, (cell v.val).1) :=
    glue_left _ _ c t _ (collapse_rim (v := sndD v.val) hv)
  have r (t : I) (v : Rim (E × F)) (hv : ‖v.val.val.1‖ = 1) :
      k (t, attach v) = Q (t, (cell v.val).2) :=
    glue_right _ _ c t _ (collapse_rim (v := fstD v.val) hv)
  refine { toFun := fun z ↦ k (z.1, attach z.2)
           continuous_toFun :=
             k.continuous.comp (continuous_fst.prodMk (attach.continuous.comp continuous_snd))
           map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }
  · intro v; rcases rim_cases v with hv | hv
    · rw [r _ _ hv, Q.apply_zero, bracket_second _ _ _ _ hv]
    · rw [l _ _ hv, P.apply_zero, bracket_first _ _ _ _ hv]
  · intro v; rcases rim_cases v with hv | hv
    · rw [r _ _ hv, Q.apply_one, bracket_second _ _ _ _ hv]
    · rw [l _ _ hv, P.apply_one, bracket_first _ _ _ _ hv]
  · intro t v hv
    change k (t, attach v) = bracket f g h v
    rw [l _ _ hv.2, bracket_first _ _ _ _ hv.2]
    exact P.eq_fst t (collapse_rim (v := fstD v.val) hv.1)

/-- **Naturality of the Whitehead attaching representative.** Postcomposing both based
sphere maps with the same continuous map gives exactly the postcomposition of the
original bracket on the product-disk boundary, before passage to homotopy classes.

Source: Derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.52, p. 381, using its wedge-map definition. -/
theorem bracket_comp (k : C(X, Y)) (f : C(OnePoint E, X)) (g : C(OnePoint F, X)) (h) :
    bracket (k.comp f) (k.comp g) (congrArg k h) = k.comp (bracket f g h) := by
  ext v; rcases rim_cases v with hv | hv
  · exact (bracket_second _ _ _ _ hv).trans (congrArg k (bracket_second f g h v hv)).symm
  · exact (bracket_first _ _ _ _ hv).trans (congrArg k (bracket_first f g h v hv)).symm

private def preUnit {A : Type*} [TopologicalSpace A] {a : A} {e : X} {l : C(X, X)}
    (U : l.HomotopyRel (.id X) {e}) (f : C(A, X)) (hf : f a = e) :
    (l.comp f).HomotopyRel f {a} where
  toFun z := U (z.1, f z.2)
  continuous_toFun := U.continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))
  map_zero_left z := U.apply_zero (f z)
  map_one_left z := U.apply_one (f z)
  prop' t _ hz := U.eq_fst t ((congrArg f hz).trans hf)

/-- **Whitehead products vanish at the unit of an H-space.** If the sphere maps send
infinity to the unit of an H-space, their Whitehead representative is nullhomotopic.
The left and right unit laws need only hold up to homotopies fixing the unit; a strict
two-sided unit, associativity, and path connectedness are not required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Exercise 37, p. 392, poses vanishing for a path-connected
H-space. The stated unit-based version and proof are derived here. -/
theorem hSpace_null [HSpace X] (f : C(OnePoint E, X)) (g : C(OnePoint F, X))
    (hf : f ∞ = HSpace.e) (hg : g ∞ = HSpace.e) :
    (bracket f g (hf.trans hg.symm)).Nullhomotopic := by
  let P := preUnit HSpace.hmulE f hf
  let Q := preUnit HSpace.eHmul g hg
  let l : C(OnePoint E, X) :=
    (HSpace.hmul.comp ((ContinuousMap.id X).prodMk (.const X HSpace.e))).comp f
  let r : C(OnePoint F, X) :=
    (HSpace.hmul.comp ((ContinuousMap.const X HSpace.e).prodMk (.id X))).comp g
  have h : l ∞ = r ∞ := by
    change HSpace.hmul (f ∞, HSpace.e) = HSpace.hmul (HSpace.e, g ∞); rw [hf, hg]
  have extn : (bracket l r h).Nullhomotopic := (extends_iff l r h).mp
    ⟨HSpace.hmul.comp (f.prodMap g), fun x ↦ congrArg (fun z ↦ HSpace.hmul (f x, z)) hg,
      fun y ↦ congrArg (fun z ↦ HSpace.hmul (z, g y)) hf⟩
  obtain ⟨v, H⟩ := extn
  exact ⟨v, (Homotopic.symm ⟨(bracketHomotopy h (hf.trans hg.symm) P Q).toHomotopy⟩).trans H⟩

section Square

-- In degree one use the oriented interval from -1 to 1, and traverse the boundary
-- counterclockwise starting at (-1,-1).
private def segment : I ≃ₜ Disk ℝ where
  toFun t := ⟨2 * t.val - 1, mem_closedBall_zero_iff.mpr (by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [t.2.1, t.2.2])⟩
  invFun d := ⟨(d.val + 1) / 2, by
    have h := abs_le.mp (mem_closedBall_zero_iff.mp d.property : |d.val| ≤ 1)
    constructor <;> linarith [h.1, h.2]⟩
  left_inv t := Subtype.ext (by dsimp; ring)
  right_inv d := Subtype.ext (by dsimp; ring)
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

private lemma negEnd : ‖(segment 0).val‖ = 1 := by change |2 * (0 : ℝ) - 1| = 1; norm_num
private lemma posEnd : ‖(segment 1).val‖ = 1 := by change |2 * (1 : ℝ) - 1| = 1; norm_num

/-- **An oriented traversal of the one-point circle.** Identify the endpoints of
$[-1,1]$ to infinity and follow the interval from $-1$ to $1$. This gives a loop in
$\mathbb R^+$ based at infinity, fixing the orientation used for both input circles.

Source: This parametrization fixes conventions for the degree-one case in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.52, p. 381. -/
def traversal : Path (∞ : OnePoint ℝ) ∞ where
  toFun t := collapse (segment t)
  continuous_toFun := quotient_collapse.continuous.comp segment.continuous
  source' := collapse_rim negEnd
  target' := collapse_rim posEnd

private lemma traversal_quotient : IsQuotientMap traversal :=
  quotient_collapse.comp segment.isQuotientMap
private lemma at_end {t : I} (h : ‖(segment t).val‖ = 1) : t = 0 ∨ t = 1 := by
  change |2 * t.val - 1| = 1 at h
  rcases le_or_gt 0 (2 * t.val - 1) with hp | hn
  · rw [abs_of_nonneg hp] at h; right; apply Subtype.ext; change t.val = 1; linarith
  · rw [abs_of_neg hn] at h; left; apply Subtype.ext; change t.val = 0; linarith

private lemma loop_factors {x : X} (p : Path x x) : FactorsThrough p traversal := by
  intro s t eq
  rcases collapse_eq.mp (show collapse (segment s) = collapse (segment t) from eq) with e | h
  · exact congrArg p (segment.injective e)
  · rcases at_end h.1 with rfl | rfl <;> rcases at_end h.2 with rfl | rfl <;> simp

/-- **A circle map representing a given based loop.** For a loop $p$ at $x$ there is a
continuous map from the one-point compactification of the real line to the target that
sends infinity to $x$ and recovers $p$ pointwise along the oriented interval traversal.

Source: This quotient-map realization is derived here for the circle inputs in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.1, pp. 340–341, and Example 4.52, p. 381. -/
def ofLoop {x : X} (p : Path x x) : C(OnePoint ℝ, X) :=
  traversal_quotient.lift (f := traversal.toContinuousMap) p.toContinuousMap (loop_factors p)
theorem ofLoop_traversal {x : X} (p : Path x x) (t : I) : ofLoop p (traversal t) = p t :=
  DFunLike.congr_fun
    (traversal_quotient.lift_comp (f := traversal.toContinuousMap) _ (loop_factors p)) t
theorem ofLoop_infty {x : X} (p : Path x x) : ofLoop p ∞ = x := by
  simpa only [traversal.source, p.source] using ofLoop_traversal p 0

private def vertex (i j : I) (hi : ‖(segment i).val‖ = 1) : Rim (ℝ × ℝ) :=
  ⟨pairD (segment i) (segment j), rim_of_first (z := pairD _ _) hi⟩
private def horizontal (j : I) (hj : ‖(segment j).val‖ = 1) :
    Path (vertex 0 j negEnd) (vertex 1 j posEnd) where
  toFun t := ⟨pairD (segment t) (segment j), rim_of_second (z := pairD _ _) hj⟩
  continuous_toFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp segment.continuous).prodMk continuous_const
  source' := rfl
  target' := rfl
private def vertical (i : I) (hi : ‖(segment i).val‖ = 1) :
    Path (vertex i 0 hi) (vertex i 1 hi) where
  toFun t := vertex i t hi
  continuous_toFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    exact continuous_const.prodMk (continuous_subtype_val.comp segment.continuous)
  source' := rfl
  target' := rfl

-- The specified vertex of the attaching circle.
def corner : Rim (ℝ × ℝ) := vertex 0 0 negEnd

/-- **Counterclockwise boundary circuit of the product of two intervals.** Start at
$(-1,-1)$, traverse the bottom and right edges in the increasing directions, then the top
and left edges in the decreasing directions. The result is a based loop in the boundary
of the square, using path concatenation in travel order.

Source: This oriented circuit is specified here for the commutator calculation in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.52, p. 381. -/
def circuit : Path corner corner := (((horizontal 0 negEnd).trans (vertical 1 posEnd)).trans
  (horizontal 1 posEnd).symm).trans (vertical 0 negEnd).symm

private lemma corner_val (f g : C(OnePoint ℝ, X)) (h : f ∞ = g ∞) (i j : I)
    (hi : ‖(segment i).val‖ = 1) (hj : ‖(segment j).val‖ = 1) :
    bracket f g h (vertex i j hi) = f ∞ := by
  rw [bracket_first _ _ _ _ hj]; exact congrArg f (collapse_rim hi)

/-- **The degree-one Whitehead boundary word.** Given loops $p,q$ based at the same
point, their circle maps send the counterclockwise product-cell boundary circuit to
$p$ followed by $q$, then $p^{-1}$ and $q^{-1}$. Thus with categorical composition as
fundamental-group multiplication, its class is $[q]^{-1}[p]^{-1}[q][p]$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.52, p. 381, states the commutator description.
The displayed order specifies the orientation and multiplication conventions here. -/
theorem circuit_word {x : X} (p q : Path x x) :
    let h := (ofLoop_infty p).trans (ofLoop_infty q).symm
    ∃ e : bracket (ofLoop p) (ofLoop q) h corner = x,
      ((circuit.map (bracket (ofLoop p) (ofLoop q) h).continuous).cast e.symm e.symm) =
        ((p.trans q).trans p.symm).trans q.symm := by
  intro h; let b := bracket (ofLoop p) (ofLoop q) h
  have c (i j : I) (hi hj) : b (vertex i j hi) = x :=
    (corner_val _ _ h i j hi hj).trans (ofLoop_infty p)
  have l (j : I) (hj) : ((horizontal j hj).map b.continuous).cast (c 0 j negEnd hj).symm
      (c 1 j posEnd hj).symm = p := by
    apply Path.ext; funext t
    exact (bracket_first (ofLoop p) (ofLoop q) h ((horizontal j hj) t) hj).trans
      (ofLoop_traversal p t)
  have r (i : I) (hi) : ((vertical i hi).map b.continuous).cast (c i 0 hi negEnd).symm
      (c i 1 hi posEnd).symm = q := by
    apply Path.ext; funext t
    exact (bracket_second (ofLoop p) (ofLoop q) h ((vertical i hi) t) hi).trans
      (ofLoop_traversal q t)
  refine ⟨c 0 0 negEnd negEnd, ?_⟩
  unfold corner at *
  change (((((horizontal 0 negEnd).trans (vertical 1 posEnd)).trans _).trans _).map
    b.continuous).cast _ _ = _
  simp only [Path.map_trans, ← Path.map_symm]
  rw [Path.cast_trans _ _ _ (c 0 1 negEnd posEnd).symm _,
    Path.cast_trans _ _ _ (c 1 1 posEnd posEnd).symm _,
    Path.cast_trans _ _ _ (c 1 0 posEnd negEnd).symm _, Path.cast_symm, Path.cast_symm, l, r, l, r]

/-- **A noncommuting loop pair obstructs extension over the torus.** If the Whitehead
representative of the circle maps of two loops is nullhomotopic, their classes commute
in the fundamental group at the common basepoint. In particular, if they do not commute,
the prescribed axis maps cannot extend over the product of circles.

Source: Derived here from the degree-one commutator description in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.52, p. 381. -/
theorem commute_of_null {x : X} (p q : Path x x)
    (hn : (bracket (ofLoop p) (ofLoop q)
      ((ofLoop_infty p).trans (ofLoop_infty q).symm)).Nullhomotopic) :
    Commute (FundamentalGroup.fromPath (.mk p)) (FundamentalGroup.fromPath (.mk q)) := by
  let b := bracket (ofLoop p) (ofLoop q) ((ofLoop_infty p).trans (ofLoop_infty q).symm)
  obtain ⟨e, word⟩ := circuit_word p q
  obtain ⟨k, hk⟩ := (filler_iff b).mpr hn
  let d : Path corner.val corner.val := circuit.map continuous_subtype_val
  have : ContractibleSpace (Disk (ℝ × ℝ)) := Metric.contractibleSpace_closedBall zero_le_one
  have c : x = k corner.val := ((hk corner).trans e).symm
  have h := ((SimplyConnectedSpace.paths_homotopic d (Path.refl corner.val)).map k).pathCast c c
  have one : ((Path.refl corner.val).map k.continuous).cast c c = Path.refl x :=
    Path.ext (funext fun _ ↦ c.symm)
  have edge : (d.map k.continuous).cast c c = (circuit.map b.continuous).cast e.symm e.symm :=
    Path.ext (funext fun t ↦ hk (circuit t))
  rw [one, edge, word] at h
  let A := FundamentalGroup.fromPath (.mk p); let B := FundamentalGroup.fromPath (.mk q)
  have w : B⁻¹ * (A⁻¹ * (B * A)) = 1 := congrArg FundamentalGroup.fromPath (Quotient.sound h)
  change A * B = B * A
  calc
    A * B = A * B * (B⁻¹ * (A⁻¹ * (B * A))) := by rw [w, mul_one]
    _ = B * A := by group

end Square
end Whitehead
