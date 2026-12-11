/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import MathlibExt.Topology.Compactification.OnePoint.PartialProperMap

/-!
# A closed disk modulo its boundary

Identify the boundary of a positive-dimensional disk to a single point. Radial expansion sends
the open disk homeomorphically onto the finite part of a one-point compactification.
The resulting quotient is a sphere; the collapsed boundary may be sent to any chosen pole.
The disk may carry a finite-dimensional real norm, including the maximum norm on CW disks.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  Example 0.3, p. 6, and “Quotients”, p. 8; §2.2, Lemma 2.34(a), p. 137; §2.B, proof of
  Theorem 2B.3, p. 172.
  Page numbers here are those of that edition.
-/

public noncomputable section

open Set Topology Metric Module Submodule
open scoped OnePoint

namespace AlgebraicTopology

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Boundary identification on a closed disk.** Two points of the closed unit ball in a real
normed space represent the same point after collapsing its boundary precisely when they are
equal or both have norm one.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, “Quotients”, p. 8, for the ordinary disk. -/
@[expose] def diskBoundarySetoid : Setoid (closedBall (0 : E) 1) where
  r x y := x = y ∨ ‖x.val‖ = 1 ∧ ‖y.val‖ = 1
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ And.symm), by
    rintro a b c (rfl | ⟨ha, _⟩) h
    · exact h
    · rcases h with rfl | ⟨_, hc⟩
      · exact Or.inr ⟨ha, ‹‖b.val‖ = 1›⟩
      · exact Or.inr ⟨ha, hc⟩⟩

private def extension := PointedOnePointMap.ofOpenProperMap (ball (0 : E) 1) isOpen_ball
  ⟨(Homeomorph.unitBall (E := E)).symm, Homeomorph.unitBall.symm.continuous⟩
  (Homeomorph.unitBall (E := E)).symm.isProperMap

private def collapse : C(closedBall (0 : E) 1, OnePoint E) :=
  (extension E).extension.comp ⟨fun x => (x.val : OnePoint E),
    OnePoint.continuous_coe.comp continuous_subtype_val⟩

private theorem inside (x : closedBall (0 : E) 1) (hx : x.val ∈ ball (0 : E) 1) :
    collapse E x = ((Homeomorph.unitBall (E := E)).symm ⟨x.val, hx⟩ : OnePoint E) :=
  PointedOnePointMap.ofOpenProperMap_extension_coe _ isOpen_ball _
    (Homeomorph.unitBall (E := E)).symm.isProperMap ⟨x.val, hx⟩

private theorem outside (x : closedBall (0 : E) 1) (hx : x.val ∉ ball (0 : E) 1) :
    collapse E x = ∞ :=
  PointedOnePointMap.ofOpenProperMap_extension_of_notMem _ isOpen_ball _
    (Homeomorph.unitBall (E := E)).symm.isProperMap _ hx

omit [NormedSpace ℝ E] in
private theorem not_inside_iff (x : closedBall (0 : E) 1) :
    x.val ∉ ball (0 : E) 1 ↔ ‖x.val‖ = 1 := by
  have h : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
  rw [mem_ball_zero_iff, not_lt]; exact ⟨le_antisymm h, fun hx => hx.ge⟩

private theorem fibers (x y : closedBall (0 : E) 1) :
    (diskBoundarySetoid E).r x y ↔ collapse E x = collapse E y := by
  constructor
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact (outside E x ((not_inside_iff E x).mpr hx)).trans
        (outside E y ((not_inside_iff E y).mpr hy)).symm
  · intro h
    by_cases hx : x.val ∈ ball (0 : E) 1 <;> by_cases hy : y.val ∈ ball (0 : E) 1
    · rw [inside E x hx, inside E y hy] at h
      exact Or.inl (Subtype.ext (congrArg (Subtype.val : ball (0 : E) 1 → E)
        (Homeomorph.unitBall.symm.injective (OnePoint.coe_injective h))))
    · rw [inside E x hx, outside E y hy] at h
      exact (OnePoint.coe_ne_infty _ h).elim
    · rw [outside E x hx, inside E y hy] at h
      exact (OnePoint.infty_ne_coe _ h).elim
    · exact Or.inr ⟨(not_inside_iff E x).mp hx, (not_inside_iff E y).mp hy⟩

variable [FiniteDimensional ℝ E] [Nontrivial E]

private theorem collapseQuotient : IsQuotientMap (collapse E) := by
  apply IsQuotientMap.of_surjective_continuous _ (collapse E).continuous
  intro p
  cases p using OnePoint.rec with
  | infty =>
    obtain ⟨x, hx⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
    let b : closedBall (0 : E) 1 := ⟨x, mem_closedBall_zero_iff.mpr hx.le⟩
    exact ⟨b, outside E b ((not_inside_iff E b).mpr hx)⟩
  | coe v =>
    let x := Homeomorph.unitBall v
    refine ⟨⟨x.val, ball_subset_closedBall x.property⟩, ?_⟩
    exact (inside E _ x.property).trans (congrArg (fun e : E => (e : OnePoint E))
      (Homeomorph.unitBall.symm_apply_apply v))

/-- **A disk with its boundary collapsed is the one-point compactification of its interior.**
For a nonzero finite-dimensional real normed space $E$, the quotient of its closed unit disk
by the unit sphere is homeomorphic to the one-point compactification of $E$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 8 (disk quotient), and proof of Theorem 2B.3, p. 172 (the
sphere as a one-point compactification). The disk here may carry any finite-dimensional norm. -/
def diskBoundaryQuotientOnePoint : Quotient (diskBoundarySetoid E) ≃ₜ OnePoint E :=
  (Homeomorph.Quotient.congrRight (r' := Setoid.ker (collapse E)) (fibers E)).trans
    (collapseQuotient E).homeomorph

/-- **Finite coordinates of the disk quotient.** For a nonzero finite-dimensional real normed
space $E$, the radial disk-quotient homeomorphism sends the class of each point $x$ of norm
less than one to the finite point $x/\sqrt{1-\|x\|^2}$ in the one-point compactification of $E$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 8, for the disk quotient, not this choice of coordinates. -/
theorem diskBoundaryQuotientOnePoint_interior (x : closedBall (0 : E) 1) (hx : ‖x.val‖ < 1) :
    diskBoundaryQuotientOnePoint E (Quotient.mk _ x) =
      ((Real.sqrt (1 - ‖x.val‖ ^ 2))⁻¹ • x.val : E) :=
  inside E x (mem_ball_zero_iff.mpr hx)

/-- **The disk boundary goes to infinity.** In the radial homeomorphism from the closed disk
of a nonzero finite-dimensional real normed space, modulo its boundary, to the one-point
compactification of that space, every unit vector represents the point at infinity.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 8, and §2.B, p. 172, for the two sphere models. -/
theorem diskBoundaryQuotientOnePoint_boundary (x : closedBall (0 : E) 1) (hx : ‖x.val‖ = 1) :
    diskBoundaryQuotientOnePoint E (Quotient.mk _ x) = ∞ :=
  outside E x ((not_inside_iff E x).mpr hx)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A disk modulo its boundary is a sphere.** Let $E$ be a nonzero finite-dimensional real
normed space and $V$ a real inner product space with $\dim V=\dim E+1$. For any chosen unit
vector $p$ in $V$, the disk of $E$ with its boundary collapsed is homeomorphic to the unit
sphere of $V$, with the boundary class corresponding to $p$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, Example 0.3, p. 6, and “Quotients”, p. 8; §2.2, proof of Lemma
2.34(a), p. 137, for the standard disk and sphere. The homeomorphism here permits any norm on
the disk and any pole. -/
def diskBoundaryQuotientSphere (h : finrank ℝ V = finrank ℝ E + 1) (p : sphere (0 : V) 1) :
    Quotient (diskBoundarySetoid E) ≃ₜ sphere (0 : V) 1 := by
  have hp : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hn : p.val ≠ 0 := fun hz => by simp [hz] at hp
  letI : Fact (finrank ℝ V = finrank ℝ E + 1) := ⟨h⟩
  have hd : finrank ℝ E = finrank ℝ (ℝ ∙ p.val)ᗮ := (finrank_orthogonal_span_singleton hn).symm
  let e := (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hd).some
  exact (diskBoundaryQuotientOnePoint E).trans
    (e.toHomeomorph.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hp))

private theorem boundary_to_pole (h : finrank ℝ V = finrank ℝ E + 1)
    (p : sphere (0 : V) 1) (x : closedBall (0 : E) 1) (hx : ‖x.val‖ = 1) :
    diskBoundaryQuotientSphere E h p (Quotient.mk _ x) = p := by
  unfold diskBoundaryQuotientSphere
  simp only [Homeomorph.trans_apply, diskBoundaryQuotientOnePoint_boundary E x hx]
  rfl

/-- **Only the boundary represents the chosen pole.** Let $E$ be a nonzero finite-dimensional
real normed space and $V$ a real inner product space of dimension $\dim E+1$. Under the disk
quotient homeomorphism with specified pole $p$ on the unit sphere of $V$, a representative
$x$ maps to $p$ if and only if $\|x\|=1$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, “Quotients”, p. 8, for the single collapsed boundary class. -/
theorem diskBoundaryQuotientSphere_eq_pole_iff (h : finrank ℝ V = finrank ℝ E + 1)
    (p : sphere (0 : V) 1) (x : closedBall (0 : E) 1) :
    diskBoundaryQuotientSphere E h p (Quotient.mk _ x) = p ↔ ‖x.val‖ = 1 := by
  refine ⟨fun he => ?_, boundary_to_pole E h p x⟩
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  let b : closedBall (0 : E) 1 := ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩
  have hb := boundary_to_pole E h p b hv
  have hs := Quotient.exact ((diskBoundaryQuotientSphere E h p).injective (he.trans hb.symm))
  exact hs.elim (fun heq => heq ▸ hv) And.left

end AlgebraicTopology
