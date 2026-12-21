/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IrrationalTorus.Winding
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic

/-!
# A flow box for the subspace topology on the winding
-/

public noncomputable section
open Function Set Topology
namespace Topology.IrrationalTorus


local notation "Strip" c:arg => Ioo (c : ℝ) ((c : ℝ) + 1)
local notation "Arc" c:arg => ({turn c}ᶜ : Set UnitAddCircle)

/-- **The open interval $(c, c+1)$ wrapped onto the circle minus the class of `c`**, as a
homeomorphism induced by the quotient map. -/
def wrap (c : ℝ) : Strip c ≃ₜ Arc c :=
  (AddCircle.openPartialHomeomorphCoe (1:ℝ) c).toHomeomorphSourceTarget

lemma wrap_apply (c : ℝ) (s : Strip c) : (wrap c s).val = turn s.val := by rfl
lemma wrap_back (c : ℝ) (x : Arc c) : turn ((wrap c).symm x).val = x.val :=
  (wrap_apply ..).symm.trans (congrArg Subtype.val ((wrap c).apply_symm_apply x))

/-- **The points of `leaf a` whose first coordinate is not the class of `c`.** -/
abbrev Box (a c : ℝ) := {p : leaf a // p.val.1 ∈ Arc c}

/-- **The first coordinate of a point of `Box a c`, read in $(c, c+1)$ through `wrap c`.** -/
def clock (a c : ℝ) (p : Box a c) : Strip c := (wrap c).symm ⟨p.val.val.1,p.property⟩
lemma clock_read (a c : ℝ) (p : Box a c) : turn (clock a c p).val = p.val.val.1 := wrap_back ..
lemma clock_cont (a c : ℝ) : Continuous (clock a c) := (wrap c).symm.continuous.comp
  ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)

private def offset (a c : ℝ) (p : Box a c) : transverse a :=
  ⟨p.val.val.2-turn (a*(clock a c p).val),
    (lifted_mem ..).mp (by rw [clock_read]; exact p.val.property)⟩

private def assemble (a c : ℝ) (u : Strip c × transverse a) : Box a c := by
  let s := u.1.val; let v := turn (a*s)+u.2.val
  refine ⟨⟨(turn s,v),(lifted_mem ..).mpr ?_⟩,?_⟩
  · simp [v]
  · change turn u.1.val ∈ Arc c; rw [← wrap_apply c u.1]; exact (wrap c u.1).property

private lemma clock_assemble (a c : ℝ) (u : Strip c × transverse a) :
    clock a c (assemble a c u) = u.1 := by
  apply (wrap c).injective; apply Subtype.ext; rw [wrap_apply,clock_read,wrap_apply]; rfl

/-- **A torus winding cut along a first-coordinate seam is an interval times a cyclic transversal.**
On the winding subgroup with its torus subspace topology, omit points with first coordinate
$[c]$. The remaining open set is homeomorphic to $(c,c+1)\times\langle[a]\rangle$, with the
cyclic subgroup carrying its circle subspace topology. The chart subtracts $[as]$ from the
second coordinate, where $s$ is the marked first-coordinate lift in $(c,c+1)$.

Source: Derived for the example requested in the problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.3x, printed p. 158;
29.1x(6), p. 157 gives the flow formula. -/
def flow_box (a c : ℝ) : Box a c ≃ₜ Strip c × transverse a where
  toFun p := (clock a c p,offset a c p)
  invFun := assemble a c
  left_inv p := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext (clock_read a c p); simp [assemble,offset]
  right_inv u := by
    apply Prod.ext (clock_assemble ..); apply Subtype.ext
    change turn (a*u.1.val)+u.2.val-turn (a*(clock a c (assemble a c u)).val) = u.2.val
    rw [clock_assemble]; abel
  continuous_toFun := (clock_cont a c).prodMk (((continuous_snd.comp
    (continuous_subtype_val.comp continuous_subtype_val)).sub ((AddCircle.continuous_mk' 1).comp
      (continuous_const.mul (continuous_subtype_val.comp (clock_cont a c))))).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    have s := continuous_subtype_val.comp (continuous_fst (X := Strip c) (Y := transverse a))
    exact ((AddCircle.continuous_mk' 1).comp s).prodMk
      (((AddCircle.continuous_mk' 1).comp (continuous_const.mul s)).add
      (continuous_subtype_val.comp continuous_snd))

lemma box_read (a c : ℝ) (p : Box a c) : (flow_box a c p).1 = clock a c p ∧
    (flow_box a c p).2.val = p.val.val.2-turn (a*(clock a c p).val) := ⟨rfl,rfl⟩
lemma box_inverse (a c : ℝ) (u : Strip c × transverse a) :
    ((flow_box a c).symm u).val.val = (turn u.1.val,turn (a*u.1.val)+u.2.val) := by rfl

/-- **Changing a winding chart changes its transverse coordinate by an integral rotation.**
At a winding point in both charts, the new real lift is the old lift plus a unique integer
$n$, which may be negative. The new transverse coordinate is the old one minus $n[a]$.

Source: Derived for the example requested in the problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.3x, printed p. 158;
29.1x(6), p. 157 gives the flow formula. -/
theorem change_box (a c d : ℝ) (p : leaf a) (hc : p.val.1 ∈ Arc c) (hd : p.val.1 ∈ Arc d) :
    let u := flow_box a c ⟨p,hc⟩; let v := flow_box a d ⟨p,hd⟩
    ∃! n : ℤ, v.1.val = u.1.val + n ∧ v.2.val = u.2.val - n • turn a := by
  intro u v
  have read₁ : turn u.1.val = p.val.1 := (box_read ..).1 ▸ clock_read a c ⟨p,hc⟩
  have read₂ : turn v.1.val = p.val.1 := (box_read ..).1 ▸ clock_read a d ⟨p,hd⟩
  obtain ⟨n,hn⟩ := equal_turn.mp (read₂.trans read₁.symm)
  have times : v.1.val = u.1.val+n := by linarith
  refine ⟨n,⟨times,?_⟩,?_⟩
  · have k : turn (a*v.1.val) = turn (a*u.1.val)+n • turn a := by
      rw [times,mul_add,← turn_int_mul]; rfl
    have su : u.2.val = p.val.2-turn (a*u.1.val) := by rw [(box_read ..).1]; exact (box_read ..).2
    have sv : v.2.val = p.val.2-turn (a*v.1.val) := by rw [(box_read ..).1]; exact (box_read ..).2
    rw [su,sv,k]; abel
  · intro m hm; exact_mod_cast (show (m : ℝ) = n by linarith [hm.1])

end Topology.IrrationalTorus
