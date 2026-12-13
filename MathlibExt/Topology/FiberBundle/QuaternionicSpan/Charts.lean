/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.FiberBundle.QuaternionicSpan.Projection
public import MathlibExt.Topology.Compactification.OnePoint.ProjectiveLineHomeomorph
public import Mathlib.Topology.FiberBundle.Trivialization

/-! # Coordinate charts for the quaternionic span bundle -/

public noncomputable section
open Function Set Topology Metric Bundle
open scoped LinearAlgebra.Projectivization Quaternion

namespace Projectivization.QuaternionicSpan

variable {ι : Type}
local notation "spanPro" => projection (ι := ι)

/- The coordinate open in right quaternionic projective space. -/
def coordinateOpen (i : ι) : Set (ℙ ℍᵐᵒᵖ (ι → ℍ)) := {p | p.rep i ≠ 0}

lemma mem_coordinateOpen_mk (i : ι) (v : ι → ℍ) (hv : v ≠ 0) :
    mk ℍᵐᵒᵖ v hv ∈ coordinateOpen i ↔ v i ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℍᵐᵒᵖ v hv
  change (mk ℍᵐᵒᵖ v hv).rep i ≠ 0 ↔ _
  rw [← ha]; change v i * a.val.unop ≠ 0 ↔ _
  simp [show a.val.unop ≠ 0 from fun h => a.ne_zero (MulOpposite.unop_injective h)]

lemma isOpen_coordinateOpen (i : ι) : IsOpen (coordinateOpen i) := by
  apply isQuotientMap_mk'.isOpen_preimage.mp
  have e : mk' ℍᵐᵒᵖ ⁻¹' coordinateOpen i = {v : {w : ι → ℍ // w ≠ 0} | v.val i ≠ 0} :=
    Set.ext fun v => mem_coordinateOpen_mk i v.val v.2
  rw [e]; exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

-- Normalize on the right, not on the left. No continuity of `rep` is used.
private def frame (i : ι) (p : ℙ ℍᵐᵒᵖ (ι → ℍ)) (k : ι) := p.rep k * (p.rep i)⁻¹
private lemma frame_mk (i : ι) (v : ι → ℍ) (hv : v ≠ 0) (k : ι) :
    frame i (mk ℍᵐᵒᵖ v hv) k = v k * (v i)⁻¹ := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℍᵐᵒᵖ v hv
  unfold frame; rw [← ha]; change v k * a.val.unop * (v i * a.val.unop)⁻¹ = _
  have hn : a.val.unop ≠ 0 := fun h => a.ne_zero (MulOpposite.unop_injective h)
  simp [mul_inv_rev, ← mul_assoc, hn]

private lemma frame_self (i : ι) (p : coordinateOpen i) : frame i p.val i = 1 :=
  mul_inv_cancel₀ p.2

private lemma continuous_frame (i : ι) :
    Continuous (fun p : coordinateOpen i => frame i p.val) := by
  apply (continuousOn_iff_continuous_domRestrict (f := frame i) (s := coordinateOpen i)).mp
  apply (isQuotientMap_mk'.continuousOn_isOpen_iff (isOpen_coordinateOpen i)).mpr
  apply continuousOn_pi.mpr; intro k
  have eq (v : {w : ι → ℍ // w ≠ 0}) : frame i (mk' ℍᵐᵒᵖ v) k = v.val k * (v.val i)⁻¹ :=
    frame_mk i v.val v.2 k
  exact (((continuous_apply k).comp continuous_subtype_val).continuousOn.mul
    (((continuous_apply i).comp continuous_subtype_val).continuousOn.inv₀
      (fun v hv => (mem_coordinateOpen_mk i v.val v.2).mp hv))).congr (fun v _ => eq v)

private def part (i : ι) (v : EuclideanSpace ℂ (ι × Fin 2)) (h : block v i ≠ 0) : ℙ ℂ (Fin 2 → ℂ) :=
  mk ℂ (fun a => v (i,a)) (quaternion_ne_zero.mp h)

private def direction (i : ι) (p : spanPro ⁻¹' coordinateOpen i) : ℙ ℂ (Fin 2 → ℂ) :=
  part i p.val.rep (by
    apply (mem_coordinateOpen_mk i _ (block_ne_zero p.val.rep_ne_zero)).mp
    rw [← projection_mk _ p.val.rep_ne_zero, mk_rep]; exact p.2)

private lemma direction_mk (i : ι) (v : EuclideanSpace ℂ (ι × Fin 2)) (hv : v ≠ 0)
    (h : block v i ≠ 0) :
    direction i ⟨mk ℂ v hv, by
      change projection (mk ℂ v hv) ∈ coordinateOpen i
      rwa [projection_mk, mem_coordinateOpen_mk]⟩ = part i v h := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ v hv
  unfold direction; generalize_proofs hh
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨a.val, funext (fun j => congrArg (fun x : EuclideanSpace ℂ (ι × Fin 2) => x (i,j)) ha)⟩

private lemma continuous_direction (i : ι) : Continuous (direction i) := by
  let s := spanPro ⁻¹' coordinateOpen i
  apply (isQuotientMap_mk'.restrictPreimage_isOpen ((isOpen_coordinateOpen i).preimage
    projection.continuous)).continuous_iff.mpr
  let v (x : mk' ℂ ⁻¹' s) := x.val.val
  have h (x : mk' ℂ ⁻¹' s) : block (v x) i ≠ 0 := by
    have hx := x.2; change projection (mk ℂ (v x) x.val.2) ∈ coordinateOpen i at hx
    rwa [projection_mk, mem_coordinateOpen_mk] at hx
  have cv := continuous_pi fun a => (PiLp.continuous_apply 2 _ (i,a)).comp
    (continuous_subtype_val.comp continuous_subtype_val : Continuous v)
  exact (continuous_mk cv (fun x => quaternion_ne_zero.mp (h x))).congr
    (fun x => (direction_mk i (v x) x.val.2 (h x)).symm)

private def assemble (i : ι) (p : coordinateOpen i) (a : Fin 2 → ℂ) :=
  unblock (fun k => frame i p.val k * quaternion a)

private lemma assemble_ne (i : ι) (p : coordinateOpen i) {a : Fin 2 → ℂ} (ha : a ≠ 0) :
    assemble i p a ≠ 0 := by
  apply unblock_ne_zero; intro e; have h := congrFun e i
  simp [frame_self, quaternion_ne_zero.mpr ha] at h

private lemma assemble_smul (i : ι) (p : coordinateOpen i) (a : Fin 2 → ℂ) (c : ℂ) :
    assemble i p (c • a) = c • assemble i p a := by
  rw [← unblock_block (c • _)]; unfold assemble; apply congrArg unblock; funext k
  rw [block_smul, block_unblock, quaternion_smul, mul_assoc]

private def insertLine (i : ι) (p : coordinateOpen i) (f : ℙ ℂ (Fin 2 → ℂ)) :
    ℙ ℂ (EuclideanSpace ℂ (ι × Fin 2)) :=
  mk ℂ (assemble i p f.rep) (assemble_ne i p f.rep_ne_zero)

private lemma insert_mk (i : ι) (p : coordinateOpen i) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    insertLine i p (mk ℂ v hv) = mk ℂ (assemble i p v) (assemble_ne i p hv) := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ v hv
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨a.val, (assemble_smul i p v a.val).symm.trans (congrArg (assemble i p) ha)⟩

private lemma continuous_insert (i : ι) : Continuous (fun z : coordinateOpen i × ℙ ℂ (Fin 2 → ℂ) =>
    insertLine i z.1 z.2) := by
  apply (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk' (K := ℂ))).continuous_comp_iff.mp
  let a (z : coordinateOpen i × {v : Fin 2 → ℂ // v ≠ 0}) := assemble i z.1 z.2.val
  have hc : Continuous a := continuous_unblock.comp (continuous_pi (fun k =>
    (((continuous_apply k).comp (continuous_frame i)).comp continuous_fst).mul
      (quaternion.continuous.comp (continuous_subtype_val.comp continuous_snd))))
  exact (continuous_mk hc (fun z => assemble_ne i z.1 z.2.property)).congr
    (fun z => (insert_mk i z.1 z.2.val z.2.property).symm)

private lemma proj_insert (i : ι) (p : coordinateOpen i) (f : ℙ ℂ (Fin 2 → ℂ)) :
    projection (insertLine i p f) = p.val := by
  unfold insertLine; rw [projection_mk, ← p.val.mk_rep]
  apply (mk_eq_mk_iff' ℍᵐᵒᵖ _ _ _ _).mpr
  refine ⟨MulOpposite.op ((p.val.rep i)⁻¹ * quaternion f.rep), funext fun k => ?_⟩
  change p.val.rep k * _ = block (unblock _) k
  rw [block_unblock]; exact (mul_assoc ..).symm

private lemma mem_insert (i : ι) (p : coordinateOpen i) (f : ℙ ℂ (Fin 2 → ℂ)) :
    insertLine i p f ∈ spanPro ⁻¹' coordinateOpen i := by
  change projection _ ∈ coordinateOpen i; rw [proj_insert]; exact p.2

private lemma direction_insert (i : ι) (p : coordinateOpen i) (f : ℙ ℂ (Fin 2 → ℂ)) :
    direction i ⟨insertLine i p f, mem_insert i p f⟩ = f := by
  have h : block (assemble i p f.rep) i ≠ 0 := by
    simp [assemble, frame_self, quaternion_ne_zero.mpr f.rep_ne_zero]
  unfold insertLine
  rw [direction_mk i _ (assemble_ne i p f.rep_ne_zero) h]
  have e : (fun a => assemble i p f.rep (i,a)) = f.rep := by
    apply quaternion.injective
    change block (unblock _) i = quaternion f.rep; simp [frame_self]
  simpa only [part, e] using f.mk_rep

private lemma insert_direction (i : ι) (p : spanPro ⁻¹' coordinateOpen i) :
    insertLine i ⟨spanPro p.val, p.property⟩ (direction i p) = p.val := by
  obtain ⟨p,hp⟩ := p; induction p using Projectivization.ind with | h v hv =>
  change projection (mk ℂ v hv) ∈ coordinateOpen i at hp
  have hi := (mem_coordinateOpen_mk i _ (block_ne_zero hv)).mp (projection_mk v hv ▸ hp)
  rw [direction_mk i v hv hi, part, insert_mk i _ _ (quaternion_ne_zero.mp hi)]
  congr 1
  apply Eq.trans _ (unblock_block v); apply congrArg unblock; funext k
  change frame i (projection (mk ℂ v hv)) k * block v i = block v k
  rw [projection_mk, frame_mk, mul_assoc, inv_mul_cancel₀ hi, mul_one]

/-- **Coordinate charts of the complex-to-quaternionic projective bundle.**
Above a quaternionic line with nonzero $i$th coordinate, the chart remembers the line
and the complex line of the $i$th quaternion. To invert the chart, normalize a quaternionic
representative to have $i$th entry $1$ by multiplying on the right. Multiply that vector
on the right by a representative of the given complex line in the quaternions. The two
coordinate formulas are `chart_mk` and `chart_symm_mk`.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.2, Exercise 35, printed p. 392. The explicit charts are derived here. -/
def chart (i : ι) : (spanPro ⁻¹' coordinateOpen i) ≃ₜ coordinateOpen i × ℙ ℂ (Fin 2 → ℂ) where
  toFun p := (⟨spanPro p.val, p.2⟩, direction i p)
  invFun z := ⟨insertLine i z.1 z.2, mem_insert i z.1 z.2⟩
  left_inv p := Subtype.ext (insert_direction i p)
  right_inv z := Prod.ext (Subtype.ext (proj_insert i z.1 z.2)) (direction_insert i z.1 z.2)
  continuous_toFun := ((projection.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_direction i)
  continuous_invFun := (continuous_insert i).subtype_mk _

lemma chart_fst (i : ι) (p : spanPro ⁻¹' coordinateOpen i) :
    ((chart i p).1 : ℙ ℍᵐᵒᵖ (ι → ℍ)) = spanPro p.val := by rfl

lemma chart_mk (i : ι) (v : EuclideanSpace ℂ (ι × Fin 2)) (hv : v ≠ 0) (hi : block v i ≠ 0) :
    let p := mk ℂ v hv
    let h : projection p ∈ coordinateOpen i := by rwa [projection_mk, mem_coordinateOpen_mk]
    ((chart i) ⟨p,h⟩).2 = mk ℂ (fun a => v (i,a)) (quaternion_ne_zero.mp hi) :=
  direction_mk i v hv hi

lemma chart_symm_mk (i : ι) (v : ι → ℍ) (hi : v i ≠ 0) (a : Fin 2 → ℂ) (ha : a ≠ 0) :
    let hv : v ≠ 0 := fun e => hi (congrFun e i)
    let b : coordinateOpen i := ⟨mk ℍᵐᵒᵖ v hv, (mem_coordinateOpen_mk i v hv).mpr hi⟩
    ((chart i).symm (b, mk ℂ a ha)).val = mk ℂ
      (unblock (fun k => (v k * (v i)⁻¹) * quaternion a)) (by
        apply unblock_ne_zero; intro e; have h := congrFun e i
        simp [hi, quaternion_ne_zero.mpr ha] at h) := by
  intro hv b
  refine (insert_mk i b a ha).trans ?_
  congr 1; apply congrArg unblock; funext k; rw [show frame i b.val k = _ from frame_mk i v hv k]

lemma projection_chart_symm (i : ι) (p : coordinateOpen i) (f : ℙ ℂ (Fin 2 → ℂ)) :
    projection ((chart i).symm (p,f)).val = p.val := proj_insert i p f

/-- **Changes of quaternionic span charts act on the fibre on the left.**
Let $q$ represent a right quaternionic line with $q_i,q_k$ nonzero. In chart $i$ let
$a$ represent the fibre point, a complex line in the quaternions. Its coordinate in
chart $k$ is the complex line of $(q_k q_i^{-1})a$. Multiplication in this order
commutes with right complex rescaling of the fibre representative by `quaternion_smul`
and associativity.

Source: Derived here for the quotient-bundle problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.2, Exercise 35, printed p. 392. -/
theorem chart_change (i k : ι) (v : ι → ℍ) (hi : v i ≠ 0) (hk : v k ≠ 0)
    (a : Fin 2 → ℂ) (ha : a ≠ 0) :
    let hv : v ≠ 0 := fun e => hi (congrFun e i)
    let p := mk ℍᵐᵒᵖ v hv
    let x := (chart i).symm (⟨p, (mem_coordinateOpen_mk i v hv).mpr hi⟩, mk ℂ a ha)
    let hx : projection x.val ∈ coordinateOpen k := (projection_chart_symm ..) ▸
      (mem_coordinateOpen_mk k v hv).mpr hk
    ((chart k) ⟨x.val,hx⟩).2 = mk ℂ (quaternion.symm ((v k * (v i)⁻¹) * quaternion a)) (by
      intro e; have h := congrArg quaternion e
      simp [hi, hk, quaternion_ne_zero.mpr ha] at h) := by
  intro hv p x hx
  let b : coordinateOpen i := ⟨p,(mem_coordinateOpen_mk i v hv).mpr hi⟩
  have eq : x.val = mk ℂ (assemble i b a) (assemble_ne i b ha) := insert_mk i b a ha
  have bk : block (assemble i b a) k = (v k * (v i)⁻¹) * quaternion a := by
    change block (unblock _) k = _; rw [block_unblock, frame_mk]
  have hn : block (assemble i b a) k ≠ 0 := by rw [bk]; simp [hi,hk,quaternion_ne_zero.mpr ha]
  change direction k ⟨x.val,hx⟩ = _
  simp only [eq, direction_mk k _ (assemble_ne i b ha) hn, part]
  congr 1; apply quaternion.injective
  exact bk.trans (quaternion.apply_symm_apply _).symm

private def localTrivialization (i : ι) : Bundle.Trivialization (ℙ ℂ (Fin 2 → ℂ)) spanPro := by
  classical
  let e := chart i
  let u := coordinateOpen i
  let f (p : ℙ ℂ (EuclideanSpace ℂ (ι × Fin 2))) : ℙ ℍᵐᵒᵖ (ι → ℍ) × ℙ ℂ (Fin 2 → ℂ) :=
    if h : spanPro p ∈ u then (spanPro p, (e ⟨p,h⟩).2) else
      (spanPro p, Classical.arbitrary (ℙ ℂ (Fin 2 → ℂ)))
  let g (z : ℙ ℍᵐᵒᵖ (ι → ℍ) × ℙ ℂ (Fin 2 → ℂ)) : ℙ ℂ (EuclideanSpace ℂ (ι × Fin 2)) :=
    if h : z.1 ∈ u then (e.symm (⟨z.1,h⟩,z.2)).val else
      mk ℂ (unblock z.1.rep) (unblock_ne_zero z.1.rep_ne_zero)
  have fe (x : spanPro ⁻¹' u) : f x.val = ((e x).1.val,(e x).2) := by
    have hx : projection x.val ∈ u := x.2
    simp [f, hx, chart_fst, e]
  have ge (z : u × ℙ ℂ (Fin 2 → ℂ)) : g (z.1.val,z.2) = (e.symm z).val := by simp [g,z.1.2]
  refine { toFun := f, invFun := g, source := spanPro ⁻¹' u, target := u ×ˢ univ,
           map_source' := ?_, map_target' := ?_, left_inv' := ?_, right_inv' := ?_,
           open_source := (isOpen_coordinateOpen i).preimage projection.continuous,
           open_target := (isOpen_coordinateOpen i).prod isOpen_univ,
           continuousOn_toFun := ?_, continuousOn_invFun := ?_, baseSet := u,
           open_baseSet := isOpen_coordinateOpen i, source_eq := rfl, target_eq := rfl,
           proj_toFun := ?_ }
  · intro x hx; rw [fe ⟨x,hx⟩]; exact ⟨(e ⟨x,hx⟩).1.2,trivial⟩
  · intro z hz; rw [ge (⟨z.1,hz.1⟩,z.2)]; exact (e.symm _).2
  · intro x hx; rw [fe ⟨x,hx⟩, ge, e.symm_apply_apply]
  · intro z hz; rw [ge (⟨z.1,hz.1⟩,z.2), fe, e.apply_symm_apply]
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((continuous_subtype_val.prodMap continuous_id).comp e.continuous).congr
      (fun x => (fe x).symm)
  · apply continuousOn_iff_continuous_domRestrict.mpr
    let v (z : u ×ˢ (univ : Set (ℙ ℂ (Fin 2 → ℂ)))) : u × ℙ ℂ (Fin 2 → ℂ) :=
      (⟨z.val.1,z.2.1⟩,z.val.2)
    have cv : Continuous v := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
    exact (continuous_subtype_val.comp (e.symm.continuous.comp cv)).congr (fun z => (ge (v z)).symm)
  · intro x hx; change (f x).1 = projection x; rw [fe ⟨x,hx⟩]; rfl

/-- **The quaternionic span makes odd complex projective space a two-sphere bundle.**
For each $n\ge0$, send a complex line in $\mathbb C^{2(n+1)}$ to its right quaternionic
span in $\mathbb H^{n+1}$. Every point of quaternionic projective space has an open
neighborhood over which this projection is a product with the unit two-sphere.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.2, Exercise 35, printed p. 392. -/
theorem sphere_bundle (n : ℕ) (p : ℙ ℍᵐᵒᵖ (Fin (n + 1) → ℍ)) :
    ∃ t : Bundle.Trivialization (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (projection (ι := Fin (n + 1))), p ∈ t.baseSet := by
  obtain ⟨i,hi⟩ : ∃ i, p.rep i ≠ 0 := by
    by_contra! h; exact p.rep_ne_zero (funext h)
  exact ⟨(localTrivialization i).transFiberHomeomorph complexProjectiveLineHomeomorphSphere, hi⟩

end Projectivization.QuaternionicSpan
