/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.RectangleReflections.Orientation
public import MathlibExt.Topology.Quotient.RectangleReflections.Invariants
import Mathlib.Tactic

/-!
# Passing from the rectangular translation lattice to a marked torus
-/

public noncomputable section
open Set Filter DihedralGroup Complex Function Topology
namespace Topology.RectangleReflections

/-- The unit complex number $\exp(i\pi x/a)$. -/
@[expose]
def phase (a x : ℝ) := Circle.exp (Real.pi / a * x)

lemma phase_open {a : ℝ} (ha : 0 < a) : IsOpenQuotientMap (phase a) := by
  let e := Homeomorph.mulLeft₀ (Real.pi/a) (div_ne_zero Real.pi_ne_zero ha.ne')
  have expOpen : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective,Circle.exp.continuous,isLocalHomeomorph_circleExp.isOpenMap⟩
  exact expOpen.comp e.isOpenQuotientMap

lemma phase_translate {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    phase a y = phase a x ↔ ∃ i : ZMod 0, move a (r i) x = y := by
  rw [phase,phase,Circle.exp_eq_exp]; constructor
  · rintro ⟨k,h⟩; use index.symm k
    change x+2*a*(index (index.symm k) : ℝ) = y; rw [index.apply_symm_apply]
    field_simp [ha.ne'] at h; linarith
  · rintro ⟨i,rfl⟩; use index i; change Real.pi / a * (x + 2*a*(index i : ℝ)) = _
    field_simp

lemma phase_reverse {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    phase a y = (phase a x)⁻¹ ↔ ∃ i : ZMod 0, move a (sr i) x = y := by
  have flip (t : ℝ) : phase a (-t) = (phase a t)⁻¹ := by simp [phase]
  rw [← inv_inj,← flip,inv_inv,phase_translate ha]; apply exists_congr; intro i
  change x+2*a*(index i : ℝ) = -y ↔ -(x+2*a*(index i : ℝ)) = y
  constructor <;> intro h <;> linarith

/-- The map $(x,y)\mapsto(\exp(i\pi x/a),\exp(i\pi y/b))$ from the plane to the torus. -/
@[expose]
def torus (a b : ℝ) : (ℝ × ℝ) → Circle × Circle := Prod.map (phase a) (phase b)

lemma torus_open {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsOpenQuotientMap (torus a b) :=
  (phase_open ha).prodMap (phase_open hb)

lemma even_fibers {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : ℝ × ℝ) :
    marks (torus a b p) = marks (torus a b q) ↔ ∃ g : even, motion a b g.val p = q := by
  rw [marks_eq]; constructor
  · rintro (e|e)
    · obtain ⟨i,hi⟩ := (phase_translate ha _ _).mp (congrArg Prod.fst e)
      obtain ⟨j,hj⟩ := (phase_translate hb _ _).mp (congrArg Prod.snd e)
      exact ⟨⟨(r i,r j),rfl⟩,Prod.ext hi hj⟩
    · obtain ⟨i,hi⟩ := (phase_reverse ha _ _).mp (congrArg Prod.fst e)
      obtain ⟨j,hj⟩ := (phase_reverse hb _ _).mp (congrArg Prod.snd e)
      exact ⟨⟨(sr i,sr j),rfl⟩,Prod.ext hi hj⟩
  · rintro ⟨⟨⟨g,h⟩,evenly⟩,rfl⟩; change reversed g = reversed h at evenly
    cases g with | r i | sr i => cases h with | r j | sr j =>
      first | exact Bool.noConfusion evenly | exact Or.inl (Prod.ext
        ((phase_translate ha _ _).mpr ⟨i,rfl⟩) ((phase_translate hb _ _).mpr ⟨j,rfl⟩)) |
        exact Or.inr (Prod.ext ((phase_reverse ha _ _).mpr ⟨i,rfl⟩)
          ((phase_reverse hb _ _).mpr ⟨j,rfl⟩))

/-- The point $(\operatorname{re}u,\operatorname{re}v)$ of `board` attached to a point $(u,v)$ of
the torus. -/
@[expose]
def basepoint (t : Circle × Circle) : board := ⟨(marks t).val.1,(marks t).property.1⟩

lemma full_fibers {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : ℝ × ℝ) :
    basepoint (torus a b p) = basepoint (torus a b q) ↔
      ∃ g, motion a b g p = q := by
  have axis {l : ℝ} (hl : 0 < l) (x y : ℝ) :
      (phase l x).val.re = (phase l y).val.re ↔ ∃ g, move l g x = y := by
    rw [same_real,phase_translate hl,phase_reverse hl]; constructor
    · rintro (⟨i,e⟩|⟨i,e⟩); exacts [⟨r i,e⟩,⟨sr i,e⟩]
    · rintro ⟨g,e⟩; cases g with | r i => exact Or.inl ⟨i,e⟩ | sr i => exact Or.inr ⟨i,e⟩
  constructor
  · intro eq; obtain ⟨g,hg⟩ := (axis ha _ _).mp (congrArg (fun z : board => z.val.1) eq)
    obtain ⟨h,hh⟩ := (axis hb _ _).mp (congrArg (fun z : board => z.val.2) eq)
    exact ⟨(g,h),Prod.ext hg hh⟩
  · rintro ⟨g,rfl⟩; exact Subtype.ext (Prod.ext ((axis ha _ _).mpr ⟨g.1,rfl⟩)
      ((axis hb _ _).mpr ⟨g.2,rfl⟩))

/-- **Two scaled circle angles realize the quotient by the full translation lattice.**
For a rectangle with side lengths $a,b>0$, the two phase coordinates are an open quotient map
from the plane to the two-torus. Two points have the same phases exactly when they differ by
integer multiples of $2a$ and $2b$ in the respective coordinates.

Source: Derived here for the group and orbit spaces posed as exercises in O. Viro, O. Ivanov, N.
Netsvetaev and V. Kharlamov, [*Elementary Topology: Problem
Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf), the
authors' undated copy (the copy prints no edition or year), §29, Problems 29.6x and 29.7x,
printed p. 158. -/
theorem translation_torus {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsOpenQuotientMap (torus a b) ∧ ∀ p q, torus a b q = torus a b p ↔
    ∃ i j : ℤ, q = (p.1+2*a*i,p.2+2*b*j) := by
  refine ⟨torus_open ha hb,?_⟩; intro p q; constructor
  · intro eq; obtain ⟨i,hi⟩ := (phase_translate ha _ _).mp (congrArg Prod.fst eq)
    obtain ⟨j,hj⟩ := (phase_translate hb _ _).mp (congrArg Prod.snd eq)
    exact ⟨index i,index j,Prod.ext hi.symm hj.symm⟩
  · rintro ⟨i,j,rfl⟩; apply Prod.ext
    · apply (phase_translate ha _ _).mpr; use index.symm i; simp [move]
    · apply (phase_translate hb _ _).mpr; use index.symm j; simp [move]

end Topology.RectangleReflections
