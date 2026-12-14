/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.VectorBundle.MobiusFixedLine
import Mathlib.Tactic

/-! # Continuous roots and sections of the fixed-line bundle -/
noncomputable section
open Complex Set Function Topology
open scoped ComplexConjugate
namespace MobiusLine
variable {X : Type*} [TopologicalSpace X] (a : C(X, Circle))
local notation "Total" T:arg b:arg => {p : T × ℂ // Prod.snd p ∈ line (b (Prod.fst p))}

public def rootChart (s : C(X, Circle)) (hs : ∀ x, s x ^ 2 = a x) : Total X a ≃ₜ X × ℝ := by
  let f (p : Total X a) := (p.val.1, (p.val.2 * conj (s p.val.1 : ℂ)).re)
  let g (q : X × ℝ) : Total X a := ⟨(q.1, q.2 • (s q.1 : ℂ)),
    (line _).smul_mem _ ((unit_mem ..).mpr (hs q.1))⟩
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
           continuous_toFun := ?_, continuous_invFun := ?_ }
  · intro p; apply Subtype.ext; refine Prod.ext ?_ ?_
    · rfl
    let v : line (a p.val.1) := ⟨p.val.2, p.property⟩
    have e := congrArg Subtype.val ((basisAt _ (hs p.val.1)).apply_symm_apply v)
    simpa only [basisAt_apply, basisAt_read] using e
  · intro q; refine Prod.ext ?_ ?_
    · rfl
    have e := (basisAt _ (hs q.1)).symm_apply_apply q.2
    simpa only [basisAt_read, basisAt_apply] using e
  · dsimp [f]; fun_prop
  · exact (continuous_fst.prodMk (continuous_snd.smul
      (continuous_subtype_val.comp (s.continuous.comp continuous_fst)))).subtype_mk _

public theorem rootChart_apply (s : C(X, Circle)) (hs : ∀ x, s x ^ 2 = a x) (p : Total X a) :
    rootChart a s hs p = (p.val.1, (p.val.2 * conj (s p.val.1 : ℂ)).re) := by rfl

public theorem rootChart_symm (s : C(X, Circle)) (hs : ∀ x, s x ^ 2 = a x) (q : X × ℝ) :
    ((rootChart a s hs).symm q).val = (q.1, q.2 • (s q.1 : ℂ)) := by rfl

/-- **When a real fixed-line family has a nowhere-zero section.**
For any continuous circle-valued function, a nowhere-zero continuous choice of vectors
in its fixed lines exists if and only if the function has a continuous circle-valued
square root.

Source: Derived here for the twisted-line example in J. Davis and P. Kirk, *Lecture Notes
in Algebraic Topology*, Graduate Studies in Mathematics 35 (2001), §2.2, p. 31
([author PDF](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=48)). -/
public theorem section_iff_root :
    (∃ f : C(X, ℂ), ∀ x, f x ∈ line (a x) ∧ f x ≠ 0) ↔
      ∃ s : C(X, Circle), ∀ x, s x ^ 2 = a x := by
  constructor
  · rintro ⟨f, hf⟩
    let s (x : X) : Circle := ⟨‖f x‖⁻¹ • f x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hf x).2)])⟩
    refine ⟨⟨s, ((f.continuous.norm.inv₀ (fun x ↦ norm_ne_zero_iff.mpr (hf x).2)).smul
      f.continuous).subtype_mk _⟩, fun x ↦ (unit_mem (a x) (s x)).mp ?_⟩
    exact (line _).smul_mem _ (hf x).1
  · rintro ⟨s, hs⟩; exact ⟨⟨fun x ↦ (s x : ℂ), continuous_subtype_val.comp s.continuous⟩,
      fun x ↦ ⟨(unit_mem ..).mpr (hs x), (s x).coe_ne_zero⟩⟩

/-- **Continuous square roots classify global fixed-line product charts.**
For a continuous circle-valued parameter on an arbitrary space, the fixed-line total space
is homeomorphic over its base to the product with the real line exactly when the parameter
has a continuous square root. The homeomorphism is not required to be linear.

Source: Derived here for the twisted-line example in J. Davis and P. Kirk, *Lecture Notes
in Algebraic Topology*, Graduate Studies in Mathematics 35 (2001), §2.2, p. 31
([author PDF](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=48)). -/
public theorem product_iff_root :
    (∃ e : Total X a ≃ₜ X × ℝ, ∀ p, (e p).1 = p.val.1) ↔
      ∃ s : C(X, Circle), ∀ x, s x ^ 2 = a x := by
  constructor
  · rintro ⟨e, he⟩; apply (section_iff_root a).mp
    let q (r : ℝ) (x : X) := e.symm (x, r)
    have base (r : ℝ) (x : X) : (q r x).val.1 = x :=
      (he _).symm.trans (congrArg Prod.fst (e.apply_symm_apply (x, r)))
    have mem (r : ℝ) (x : X) : (q r x).val.2 ∈ line (a x) := by
      have h := (q r x).property; change _ ∈ line (a (q r x).val.1) at h
      rwa [base r x] at h
    have c (r : ℝ) : Continuous (fun x ↦ (q r x).val.2) := continuous_snd.comp
      (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const)))
    refine ⟨⟨fun x ↦ (q 1 x).val.2 - (q 0 x).val.2, (c 1).sub (c 0)⟩, fun x ↦
      ⟨(line _).sub_mem (mem 1 x) (mem 0 x), ?_⟩⟩
    intro h; have eq : q 1 x = q 0 x := Subtype.ext <| Prod.ext ((base 1 x).trans (base 0 x).symm)
      (sub_eq_zero.mp h)
    exact one_ne_zero (congrArg Prod.snd (e.symm.injective eq))
  · rintro ⟨s, hs⟩; exact ⟨rootChart a s hs, fun p ↦ congrArg Prod.fst (rootChart_apply ..)⟩

public theorem local_roots (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ s : C(U, Circle), ∀ y, s y ^ 2 = a y.val := by
  obtain ⟨u, hu⟩ := exists_unit (a x)
  let f (y : X) : ℂ := u + (a y : ℂ) * conj (u : ℂ)
  have hf : Continuous f := continuous_const.add
    ((continuous_subtype_val.comp a.continuous).mul continuous_const)
  let U := {y | f y ≠ 0}
  have hunit (y : X) : (a y : ℂ) * conj (a y : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have mem (y : X) : f y ∈ line (a y) := by
    rw [mem_line]; simp only [f, map_add, map_mul, conj_conj]; linear_combination (u : ℂ) * hunit y
  refine ⟨U, isOpen_ne_fun hf continuous_const, ?_, ?_⟩
  · change (u : ℂ) + (a x : ℂ) * conj (u : ℂ) ≠ 0
    rw [(mem_line ..).mp ((unit_mem ..).mpr hu)]; simp [← two_mul]
  · let b : C(U, Circle) := ⟨fun y ↦ a y.val, a.continuous.comp continuous_subtype_val⟩
    exact (section_iff_root b).mp ⟨⟨fun y ↦ f y.val, hf.comp continuous_subtype_val⟩,
      fun y ↦ ⟨mem y.val, y.property⟩⟩

/-- **Real fixed-line families are locally products over the base.**
Every base point of a continuous fixed-line family has an open neighborhood whose entire
inverse image is homeomorphic to the product of that neighborhood and the real line,
with the first coordinate equal to the original projection.

Source: Derived here for the twisted-line example in J. Davis and P. Kirk, *Lecture Notes
in Algebraic Topology*, Graduate Studies in Mathematics 35 (2001), §2.2, p. 31
([author PDF](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=48)). -/
public theorem local_product (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ e : {p : Total X a // p.val.1 ∈ U} ≃ₜ U × ℝ, ∀ p, (e p).1.val = p.val.val.1 := by
  obtain ⟨U, op, hx, s, hs⟩ := local_roots a x
  let b : C(U, Circle) := ⟨fun y ↦ a y.val, a.continuous.comp continuous_subtype_val⟩
  let restrict : {p : Total X a // p.val.1 ∈ U} ≃ₜ Total U b :=
    { toFun := fun p ↦ ⟨(⟨p.val.val.1, p.property⟩, p.val.val.2), p.val.property⟩
      invFun := fun q ↦ ⟨⟨(q.val.1.val, q.val.2), q.property⟩, q.val.1.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨U, op, hx, restrict.trans (rootChart b s hs), fun p ↦
    congrArg (fun q : U × ℝ ↦ q.1.val) (rootChart_apply b s hs (restrict p))⟩

end MobiusLine
end
