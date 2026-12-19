/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.VectorBundle.MobiusFixedLine
import Mathlib.Tactic

/-! # The marked trivialization of the doubled fixed line -/
noncomputable section
open Complex Function
open scoped ComplexConjugate
namespace MobiusLine

private def part (z : Circle) (t : ℂ) : line z := ⟨(t + (z : ℂ) * conj t) / 2, by
  rw [mem_line]; simp only [map_div₀, map_add, map_mul, conj_conj, map_ofNat]
  have h : (z : ℂ) * conj (z : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  field_simp; linear_combination t * h⟩

private lemma part_fixed {z : Circle} (v w : line z) : part z (v.val + I * w.val) = v := by
  apply Subtype.ext; change (_ + (z : ℂ) * conj _) / 2 = v.val
  simp only [map_add, map_mul, conj_I]; apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  linear_combination ((mem_line z _).mp v.property) - I * ((mem_line z _).mp w.property)

private lemma negI_join (v w : ℂ) : -I * (v + I * w) = w + I * -v := by
  linear_combination -w * Complex.I_sq

private lemma join_parts (z : Circle) (t : ℂ) :
    (part z t).val + I * (part z (-I * t)).val = t := by
  change (_ + (z : ℂ) * conj _) / 2 + I * ((_ + (z : ℂ) * conj _) / 2) = _
  simp only [map_mul, map_neg, conj_I, neg_neg]; field_simp
  linear_combination ((z : ℂ) * conj t - t) * Complex.I_sq

private lemma continuous_part : Continuous (fun p : Circle × ℂ ↦ (part p.1 p.2).val) := by
  change Continuous (fun p : Circle × ℂ ↦ (p.2 + (p.1 : ℂ) * conj p.2) / 2); fun_prop

/-- **Two copies of a reflection line give a real plane.**
For a unit complex number $z$, let $L_z=\{v\in\mathbb C : z\bar v=v\}$, a real line. This is
the continuous real-linear equivalence $(v,w)\mapsto v+iw$ from $L_z\times L_z$ onto
$\mathbb C$ (as a real space), with inverse
$t\mapsto\bigl((t+z\bar t)/2,\ (-it+z\overline{(-it)})/2\bigr)$.

Source: Derived here for the twisted-line example in J. Davis and P. Kirk, *Lecture Notes
in Algebraic Topology*, Graduate Studies in Mathematics 35 (2001), §2.2, p. 31
([author PDF](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=48)). -/
public def doubleFiber (z : Circle) : (line z × line z) ≃L[ℝ] ℂ where
  toFun p := p.1.val + I * p.2.val
  invFun t := (part z t, part z (-I * t))
  map_add' p q := by change (p.1.val + q.1.val) + I * (p.2.val + q.2.val) = _; ring
  map_smul' r p := by change r • p.1.val + I * (r • p.2.val) = r • _; simp [real_smul]; ring
  left_inv p := by
    apply Prod.ext
    · exact part_fixed p.1 p.2
    · change part z (-I * (p.1.val + I * p.2.val)) = p.2
      rw [negI_join]; exact part_fixed p.2 (-p.1)
  right_inv := join_parts z
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).add
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  continuous_invFun :=
    ((continuous_part.comp (continuous_const.prodMk continuous_id)).subtype_mk _).prodMk
    ((continuous_part.comp (continuous_const.prodMk
      (continuous_const.mul continuous_id))).subtype_mk _)

public theorem doubleFiber_apply (z : Circle) (v w : line z) :
    doubleFiber z (v, w) = v.val + I * w.val := by rfl

public theorem first_part (z : Circle) (t : ℂ) : ((doubleFiber z).symm t).1.val =
    (t + (z : ℂ) * conj t) / 2 := by rfl

public theorem second_part (z : Circle) (t : ℂ) : ((doubleFiber z).symm t).2.val =
    (-I * t + (z : ℂ) * conj (-I * t)) / 2 := by rfl

variable {X : Type*} [TopologicalSpace X] (a : C(X, Circle))
local notation "Doubled" T:arg a:arg => {p : T × (ℂ × ℂ) //
  Prod.fst (Prod.snd p) ∈ line (a (Prod.fst p)) ∧ Prod.snd (Prod.snd p) ∈ line (a (Prod.fst p))}

/-- **Global coordinates for the doubled pullback line.**
Let $a$ be a continuous map from a topological space $X$ to the unit circle, and write
$L_z=\{v\in\mathbb C : z\bar v=v\}$. This is the homeomorphism $(x,v,w)\mapsto(x,v+iw)$ from
the triples with $v,w\in L_{a(x)}$ (subspace topology of $X\times(\mathbb C\times\mathbb C)$) onto
$X\times\mathbb C$. It commutes with the projections to $X$, and on the fibre over $x$ it is
`doubleFiber (a x)`, the map $(v,w)\mapsto v+iw$.

Source: Derived here for the twisted-line example in J. Davis and P. Kirk, *Lecture Notes
in Algebraic Topology*, Graduate Studies in Mathematics 35 (2001), §2.2, p. 31
([author PDF](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=48)). -/
public def doubleChart : Doubled X a ≃ₜ X × ℂ := by
  let f (p : Doubled X a) := (p.val.1, p.val.2.1 + I * p.val.2.2)
  let g (q : X × ℂ) : Doubled X a :=
    ⟨(q.1, (part (a q.1) q.2).val, (part (a q.1) (-I * q.2)).val),
      (part _ _).property, (part _ _).property⟩
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
           continuous_toFun := ?_, continuous_invFun := ?_ }
  · intro p
    let v : line (a p.val.1) := ⟨p.val.2.1, p.property.1⟩
    let w : line (a p.val.1) := ⟨p.val.2.2, p.property.2⟩
    have h := (doubleFiber _).symm_apply_apply (v, w)
    exact Subtype.ext (Prod.ext rfl (Prod.ext (congrArg (fun q ↦ q.1.val) h)
      (congrArg (fun q ↦ q.2.val) h)))
  · intro q; exact Prod.ext rfl (join_parts ..)
  · dsimp [f]; fun_prop
  · exact (continuous_fst.prodMk
      ((continuous_part.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_part.comp ((a.continuous.comp continuous_fst).prodMk
        (continuous_const.mul continuous_snd))))).subtype_mk _

public theorem doubleChart_apply (p : Doubled X a) :
    doubleChart a p = (p.val.1, p.val.2.1 + I * p.val.2.2) := by rfl

public theorem doubleChart_inverse (q : X × ℂ) :
    ((doubleChart a).symm q).val = (q.1, ((doubleFiber (a q.1)).symm q.2).1.val,
      ((doubleFiber (a q.1)).symm q.2).2.val) := by rfl

end MobiusLine
end
