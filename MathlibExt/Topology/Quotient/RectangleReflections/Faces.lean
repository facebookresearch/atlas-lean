/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.RectangleReflections.Invariants
public import MathlibExt.Topology.Sphere.ContinuousLinearEquiv
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# The two faces of the rectangular pillowcase
-/

public noncomputable section
open Set Metric Complex Function Topology WithLp
namespace Topology.RectangleReflections

/-- The square root $\sqrt{(1-x^2)(1-y^2)}$ at $(x,y)$. -/
@[expose]
def depth (u : ℝ × ℝ) := Real.sqrt ((1-u.1^2)*(1-u.2^2))

lemma square_room {x : ℝ} (h : |x| ≤ 1) : 0 ≤ 1-x^2 := by
  rw [← sq_abs]; nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+|x| by positivity)]

lemma depth_sq {u : ℝ × ℝ} (h : u ∈ board) : depth u ^ 2 = (1-u.1^2)*(1-u.2^2) :=
  Real.sq_sqrt (mul_nonneg (square_room ((board_iff _).mp h).1)
    (square_room ((board_iff _).mp h).2))

/-- The point of `pillow` above a point of `board`, on the upper face when the flag is true and on
the lower face otherwise. -/
@[expose]
def face (up : Bool) (u : board) : pillow :=
  ⟨(u.val,if up then depth u.val else -depth u.val),⟨u.property,by
    cases up <;> simpa using depth_sq u.property⟩⟩

lemma face_continuous (s : Bool) : Continuous (face s) := by
  unfold face; apply Continuous.subtype_mk
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> unfold depth <;> fun_prop

lemma face_cases (q : pillow) : q = face true ⟨q.val.1,q.property.1⟩ ∨
    q = face false ⟨q.val.1,q.property.1⟩ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (q.property.2.trans (depth_sq q.property.1).symm) with h|h
  exacts [Or.inl (Subtype.ext (Prod.ext rfl h)),Or.inr (Subtype.ext (Prod.ext rfl h))]

lemma seam_iff (u : board) : depth u.val = 0 ↔ ‖u.val‖ = 1 := by
  have hb := (board_iff _).mp u.property
  have h (x : ℝ) (hx : |x| ≤ 1) : 1-x^2 = 0 ↔ |x| = 1 := by
    rw [← sq_abs]; constructor <;> intro k <;> nlinarith [abs_nonneg x]
  have sq := depth_sq u.property
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_eq_iff]; constructor
  · intro eq; rw [eq,zero_pow two_ne_zero,eq_comm,mul_eq_zero] at sq
    rcases sq with e | e
    · have a := (h _ hb.1).mp e; exact Or.inl ⟨a,a.symm ▸ hb.2⟩
    · have a := (h _ hb.2).mp e; exact Or.inr ⟨a,a.symm ▸ hb.1⟩
  · rintro (⟨a,_⟩|⟨a,_⟩)
    · rw [(h _ hb.1).mpr a,zero_mul] at sq; nlinarith
    · rw [(h _ hb.2).mpr a,mul_zero] at sq; nlinarith

/-- **The two rectangular faces meet along their whole boundary and nowhere else.**
The positive and negative faces cover the invariant surface. Points from opposite faces agree
exactly at the same square coordinate of maximum norm one. Each face parametrization is
continuous and injective, and the projection onto the square forgets only the choice of face.

Source: Derived here for the orbit spaces posed as exercises in O. Viro, O. Ivanov, N.
Netsvetaev and V. Kharlamov, [*Elementary Topology: Problem
Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf), the
authors' undated copy (the copy prints no edition or year), §29, Problems 29.6x and 29.7x,
printed p. 158. -/
theorem face_seam : (∀ s, Continuous (face s) ∧ Injective (face s)) ∧
    (∀ q, q ∈ range (face true) ∪ range (face false)) ∧ ∀ u v : board,
      face true u = face false v ↔ u = v ∧ ‖u.val‖ = 1 := by
  refine ⟨fun s => ⟨face_continuous s,fun _ _ h =>
    Subtype.ext (congrArg (fun p : pillow => p.val.1) h)⟩,?_,?_⟩
  · intro q; exact (face_cases q).elim (fun e => Or.inl ⟨_,e.symm⟩) (fun e => Or.inr ⟨_,e.symm⟩)
  · intro u v; constructor
    · intro h; have eq := Subtype.ext (congrArg (fun p : pillow => p.val.1) h); subst v
      have c := congrArg (fun p : pillow => p.val.2) h; change depth u.val = -depth u.val at c
      exact ⟨rfl,(seam_iff _).mp (by linarith)⟩
    · rintro ⟨rfl,k⟩; apply Subtype.ext; refine Prod.ext rfl ?_; simp [face,(seam_iff _).mpr k]

/-- `face` as a continuous map from two copies of `board` to `pillow`. -/
@[expose]
def joinFaces : C(Bool × board, pillow) :=
  ⟨fun p => face p.1 p.2,continuous_prod_of_discrete_left.mpr face_continuous⟩

lemma glue_quotient : IsQuotientMap joinFaces := by
  have : CompactSpace board := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply IsQuotientMap.of_surjective_continuous _ joinFaces.continuous
  intro q; rcases face_cases q with h|h
  exacts [⟨(true,_),h.symm⟩,⟨(false,_),h.symm⟩]

lemma glue_fibers (p q : Bool × board) : joinFaces p = joinFaces q ↔
    p.2 = q.2 ∧ (p.1 = q.1 ∨ ‖p.2.val‖ = 1) := by
  rcases p with ⟨s,u⟩; rcases q with ⟨t,v⟩
  change face s u = face t v ↔ u = v ∧ (s = t ∨ ‖u.val‖ = 1)
  cases s <;> cases t
  · simp [(face_seam.1 false).2.eq_iff]
  · rw [eq_comm,face_seam.2.2]; simp only [Bool.false_eq_true,false_or]
    constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩
  · simp [face_seam.2.2]
  · simp [(face_seam.1 true).2.eq_iff]

lemma double_model : ∃ e : Quotient (Setoid.ker joinFaces) ≃ₜ pillow,
    ∀ p, e (Quotient.mk _ p) = face p.1 p.2 := ⟨glue_quotient.homeomorph,fun _ => rfl⟩

end Topology.RectangleReflections
