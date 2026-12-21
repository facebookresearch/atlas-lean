/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.RectangleReflections.Chamber
public import MathlibExt.Topology.Quotient.RectangleReflections.Sphere
import Mathlib.Tactic

/-!
# Marked identifications of both plane orbit spaces
-/

public noncomputable section
open Set Metric Complex Function Topology
namespace Topology.RectangleReflections

local notation "G" => DihedralGroup 0 × DihedralGroup 0

/-- The orbit relation on the plane of a subgroup `K` of the product of two infinite dihedral
groups, acting through `representation a b`. -/
@[expose]
def orbits (a b : ℝ) (K : Subgroup G) : Setoid (ℝ × ℝ) :=
  letI := MulAction.compHom (ℝ × ℝ) ((representation a b).comp K.subtype)
  MulAction.orbitRel K (ℝ × ℝ)

lemma related {a b : ℝ} (K : Subgroup G) (x y : ℝ × ℝ) :
    orbits a b K x y ↔ ∃ g : K, motion a b g.val y = x := Iff.rfl

private def realize {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (R : Setoid X)
    (f : C(X, Y)) (hf : IsQuotientMap f) (ker : ∀ x y, R x y ↔ f x = f y) : Quotient R ≃ₜ Y :=
  (Homeomorph.Quotient.congrRight (r' := Setoid.ker f) ker).trans hf.homeomorph

private lemma realize_read {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (R : Setoid X)
    (f : C(X, Y)) (hf : IsQuotientMap f) (ker : ∀ x y, R x y ↔ f x = f y) (u : X) :
    realize R f hf ker (Quotient.mk _ u) = f u := by rfl

/-- **The full rectangle-reflection orbit space is the original closed rectangle.**
For $a,b>0$ the quotient of the plane by the reflections in $x=0,a$ and $y=0,b$ is homeomorphic
to $[0,a]\times[0,b]$. The map returns each orbit to its unique representative in that rectangle.

Source: Identifying the orbit space is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov, [*Elementary Topology: Problem
Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf), the
authors' undated copy (the copy prints no edition or year), §29, Problem 29.6x, printed p. 158.
The marked representative is derived here. -/
def full_quotient {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Quotient (orbits a b ⊤) ≃ₜ chamber a b := by
  let f : C(ℝ × ℝ,board) := ⟨_,continuous_basepoint.comp (torus_open ha hb).continuous⟩
  have hf : IsQuotientMap f := base_quotient.comp (torus_open ha hb).isQuotientMap
  refine (realize _ f hf ?_).trans (chamber_chart ha hb).symm
  intro x y; rw [related]; change _ ↔ basepoint (torus a b x) = basepoint (torus a b y)
  rw [eq_comm,full_fibers ha hb]; constructor
  · rintro ⟨g,e⟩; exact ⟨g.val,e⟩
  · rintro ⟨g,e⟩; exact ⟨⟨g,trivial⟩,e⟩

lemma full_read {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ × ℝ) :
    full_quotient ha hb (Quotient.mk _ x) =
      (chamber_chart ha hb).symm (basepoint (torus a b x)) := by
  unfold full_quotient; rw [Homeomorph.trans_apply,realize_read]; rfl

lemma returns_chamber {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : chamber a b) :
    full_quotient ha hb (Quotient.mk _ u.val) = u := by
  rw [full_read,← chamber_read ha hb u,Homeomorph.symm_apply_apply]

/-- **The orientation-preserving rectangle group has the pillowcase as its marked orbit space.**
For $a,b>0$, quotient the plane by translations by $(2a,0),(0,2b)$ and the simultaneous half-turn.
The quotient is homeomorphic to the two-faced pillowcase surface: the two scaled circle phases
supply the first two real parts and the product of the imaginary parts. In particular the
quotient is a two-sphere, not the closed fundamental rectangle of the full group.

Source: Identifying this orbit space is posed as an exercise in O. Viro, O. Ivanov, N.
Netsvetaev and V. Kharlamov, [*Elementary Topology: Problem
Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf), the
authors' undated copy (the copy prints no edition or year), §29, Problem 29.7x, printed p. 158.
The marked coordinates are derived here. -/
def even_quotient {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Quotient (orbits a b even) ≃ₜ pillow :=
  realize _ ⟨_,marks_continuous.comp (torus_open ha hb).continuous⟩
    (marks_quotient.comp (torus_open ha hb).isQuotientMap) fun x y =>
      (related even x y).trans ((even_fibers ha hb y x).symm.trans eq_comm)

lemma even_read {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ × ℝ) :
    even_quotient ha hb (Quotient.mk _ x) = marks (torus a b x) := by unfold even_quotient; rfl

lemma even_sphere {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Nonempty (Quotient (orbits a b even) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨(even_quotient ha hb).trans sphere_chart⟩

end Topology.RectangleReflections
