/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
# The plane with one ray collapsed, seen from a closed half-plane
-/

public noncomputable section
open Set Complex Function Topology
namespace Topology.CollapsedPlaneRay

/-- **The collapsed ray.** The nonnegative real ray $\{z : \operatorname{Im} z=0,\
\operatorname{Re} z\ge0\}$ in $\mathbb C$. -/
@[expose]
def ray : Set ℂ := {z | z.im = 0 ∧ 0 ≤ z.re}

/-- **Closed upper half-plane.** The set $\{z : \operatorname{Im} z\ge0\}$. -/
@[expose]
def half : Set ℂ := {z | 0 ≤ z.im}

/-- **Boundary axis.** The points of `half` on the real axis. -/
@[expose]
def axis : Set half := {p | p.val.im = 0}

/-- **Collapse a set to one class.** The equivalence relation on $X$ in which two points are
related when they are equal or both lie in $S$. -/
@[expose]
def identify {X : Type*} (S : Set X) : Setoid X where
  r x y := x = y ∨ x ∈ S ∧ y ∈ S
  iseqv := ⟨fun _ => Or.inl rfl, fun {_ _} h => by tauto, fun {_ _ _} h k => by grind⟩

/-- **Squaring chart.** The class of $p^2$ in the quotient of $\mathbb C$ that collapses `ray`. -/
@[expose]
def point (p : half) : Quotient (identify ray) := Quotient.mk _ (p.val ^ 2)

/-- **Boundary point.** The real number $x$ as a point of `half`. -/
@[expose]
def foot (x : ℝ) : half := ⟨(x : ℂ), by simp [half]⟩

/-- **Collapsed class.** The class `point (foot 0)`, which is the class of the collapsed ray. -/
@[expose]
def tip := point (foot 0)

open scoped ComplexOrder in
private lemma mem_ray_iff {z : ℂ} : z ∈ ray ↔ 0 ≤ z := by
  rw [Complex.nonneg_iff]; change z.im = 0 ∧ 0 ≤ z.re ↔ _; tauto

lemma ray_iff (p : half) : p.val ^ 2 ∈ ray ↔ p ∈ axis :=
  mem_ray_iff.trans Complex.sq_nonneg_iff

lemma square_quotient : IsQuotientMap (fun p : half => p.val ^ 2) := by
  have closed : IsClosed half := isClosed_le continuous_const continuous_im
  apply ((isClosedMap_pow ℂ 2).comp closed.isClosedMap_subtype_val).isQuotientMap (by fun_prop)
  intro z; obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  by_cases h : 0 ≤ w.im
  · exact ⟨⟨w,h⟩,hw⟩
  · exact ⟨⟨-w,by change 0 ≤ (-w).im; simp; linarith⟩,by simpa using hw⟩

lemma point_quotient : IsQuotientMap point := isQuotientMap_quotient_mk'.comp square_quotient

lemma point_eq (p q : half) : point p = point q ↔ p = q ∨ p ∈ axis ∧ q ∈ axis := by
  change Quotient.mk (identify ray) _ = Quotient.mk _ _ ↔ _; rw [Quotient.eq]
  change (p.val^2 = q.val^2 ∨ p.val^2 ∈ ray ∧ q.val^2 ∈ ray) ↔ _
  rw [ray_iff,ray_iff,sq_eq_sq_iff_eq_or_eq_neg]; constructor
  · rintro ((h | h) | h)
    · exact Or.inl (Subtype.ext h)
    · have im := congrArg Complex.im h; simp only [neg_im] at im
      have hp := p.property; have hq := q.property
      change 0 ≤ p.val.im at hp; change 0 ≤ q.val.im at hq
      exact Or.inr ⟨by change p.val.im = 0; linarith,by change q.val.im = 0; linarith⟩
    · exact Or.inr h
  · rintro (rfl | h); exacts [Or.inl (Or.inl rfl), Or.inr h]

lemma point_eq_tip (p : half) : point p = tip ↔ p.val.im = 0 := by
  rw [tip,point_eq]; constructor
  · rintro (rfl | h); exacts [Complex.ofReal_im _,h.1]
  · intro h; exact Or.inr ⟨h,Complex.ofReal_im _⟩

/-- **Collapsing a plane ray is homeomorphic to collapsing the boundary of a half-plane.**
Squaring on the closed upper half-plane induces a homeomorphism from its quotient by the
whole real boundary to the quotient of the complex plane by the closed nonnegative real ray.
It sends the class of $w$ to the class of $w^2$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §22, Problem 22.7, printed p. 120,
which asks whether the ray quotient is a disk with one boundary point added to its interior. -/
def square_model : Quotient (identify axis) ≃ₜ Quotient (identify ray) :=
  (Homeomorph.Quotient.congrRight (r' := Setoid.ker point) fun x y => (point_eq x y).symm).trans
    (IsQuotientMap.homeomorph
      (f := (⟨point, point_quotient.continuous⟩ : C(half, Quotient (identify ray)))) point_quotient)

lemma square_read (p : half) : square_model (Quotient.mk _ p) = point p := by rfl

end Topology.CollapsedPlaneRay
