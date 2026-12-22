/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.InvariantTheory.ConstrainedMonomial.Action
public import MathlibExt.RingTheory.InvariantTheory.ConstrainedMonomial.Presentation
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-!
# The dihedral group on the two constrained variables
-/

@[expose] public noncomputable section
open MvPolynomial DihedralGroup
namespace ConstrainedMonomial.Plane
variable {F : Type*} [Field F] {d : ℕ}

def angles [NeZero d] {u : rootsOfUnity d F} (hu : IsPrimitiveRoot u d) :
    ZMod d ≃+ Additive (rootsOfUnity d F) := by
  have h : IsPrimitiveRoot u.val d := IsPrimitiveRoot.coe_submonoidClass_iff.mpr hu
  exact h.zmodEquivZPowers.trans (MulEquiv.subgroupCongr h.zpowers_eq).toAdditive

private def pair (c : rootsOfUnity d F) : phases (Fin 2) F d 1 :=
  ⟨![c, c⁻¹], by change (∏ i : Fin 2, ![c, c⁻¹] i) ^ 1 = 1; simp [Fin.prod_univ_two]⟩
private lemma pair_surj : Function.Surjective (pair (d := d) (F := F)) := by
  intro a; refine ⟨a.val 0, Subtype.ext (funext fun i => ?_)⟩
  have h := a.property; change (∏ i : Fin 2, a.val i) ^ 1 = 1 at h
  rw [pow_one, Fin.prod_univ_two] at h
  fin_cases i
  · rfl
  · exact ((eq_inv_of_mul_eq_one_right h).symm : _)

private lemma twoPerm (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  decide +revert

private lemma zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by omega

variable (e : ZMod d ≃+ Additive (rootsOfUnity d F))
private abbrev scalar (i : ZMod d) : Fˣ := (e i).toMul.val
private lemma scalar_add (i j : ZMod d) : scalar e (i + j) = scalar e i * scalar e j := by
  change (e (i + j)).toMul.val = _; rw [map_add]; rfl
private lemma scalar_sub (i j : ZMod d) : scalar e (i - j) = scalar e i / scalar e j := by
  change (e (i - j)).toMul.val = _; rw [map_sub]; rfl
private lemma scalar_zero : scalar e 0 = 1 := by change (e 0).toMul.val = _; rw [map_zero]; rfl

private def op : DihedralGroup d → MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F
  | .r i => substitute (pair (e i).toMul) 1
  | .sr i => substitute (pair (e (-i)).toMul) (Equiv.swap 0 1)
private lemma op_r0 (i : ZMod d) : op e (r i) (X 0) = C (scalar e i).val * X 0 := substitute_X ..
private lemma op_r1 (i : ZMod d) : op e (r i) (X 1) = C (scalar e i)⁻¹.val * X 1 := substitute_X ..
private lemma op_s0 (i : ZMod d) : op e (sr i) (X 0) = C (scalar e i).val * X 1 := by
  rw [op, substitute_X, Equiv.swap_apply_left]; change C ((scalar e (-i))⁻¹).val * X 1 = _
  simp [scalar]
private lemma op_s1 (i : ZMod d) : op e (sr i) (X 1) = C (scalar e i)⁻¹.val * X 0 := by
  rw [op, substitute_X, Equiv.swap_apply_right]; change C (scalar e (-i)).val * X 0 = _
  simp [scalar]
private lemma op_C (x : DihedralGroup d) (c : F) : op e x (C c) = C c := (op e x).commutes c

private lemma op_Cmul (x : DihedralGroup d) (c : F) (p : MvPolynomial (Fin 2) F) :
    op e x (C c * p) = C c * op e x p := by rw [map_mul, op_C]

private lemma op_mul (x y : DihedralGroup d) : op e (x * y) = (op e x).comp (op e y) := by
  ext1 i; rcases zero_or_one i with rfl | rfl <;> cases x <;> cases y
  all_goals simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, AlgHom.comp_apply, op_r0, op_r1,
    op_s0, op_s1, op_Cmul, scalar_add, scalar_sub]
  all_goals rw [← mul_assoc, ← map_mul C]; congr 2
  all_goals simp only [Units.val_mul, div_eq_mul_inv, mul_inv_rev, inv_inv]; exact mul_comm ..

/-- **Dihedral rotations scale the two variables reciprocally and reflections exchange them.**
For a field with a primitive $d$th root, $d>0$, the dihedral group of order $2d$ acts by
algebra automorphisms of the two-variable polynomial ring: rotation through $i$ steps
scales $x$ and $y$ by reciprocal roots. A reflection followed in the group product by a
rotation acts by first performing the rotation substitution and then exchanging $x,y$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.7, printed p. 326, for the two-variable dihedral
case. The oriented substitution formulas are derived here. -/
@[no_expose] def action :
    DihedralGroup d →* (MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F) := by
  have one : op e 1 = AlgHom.id F _ := by
    ext1 i; change op e (r 0) (X i) = X i
    rcases zero_or_one i with rfl | rfl
    · rw [op_r0, scalar_zero]; simp
    · rw [op_r1, scalar_zero]; simp
  exact {
    toFun := fun g => AlgEquiv.ofAlgHom (op e g) (op e g⁻¹)
      (by rw [← op_mul, mul_inv_cancel, one]) (by rw [← op_mul, inv_mul_cancel, one])
    map_one' := by ext1 x; change op e 1 x = x; rw [one]; rfl
    map_mul' := fun g h => by ext1 x; change op e (g * h) x = _; rw [op_mul]; rfl }

lemma action_X (i : ZMod d) :
    action e (r i) (X 0) = C (e i).toMul.val.val * X 0 ∧
    action e (r i) (X 1) = C (e i).toMul.val⁻¹.val * X 1 ∧
    action e (sr i) (X 0) = C (e i).toMul.val.val * X 1 ∧
    action e (sr i) (X 1) = C (e i).toMul.val⁻¹.val * X 0 :=
  ⟨op_r0 .., op_r1 .., op_s0 .., op_s1 ..⟩

private lemma scaled_X {a b : Fˣ} {i j : Fin 2}
    (h : C a.val * X i = C b.val * X j) : i = j ∧ a = b := by
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial] at h
  rcases AddMonoidAlgebra.single_inj.mp h with ⟨hm, hc⟩ | ⟨hz, _⟩
  · exact ⟨Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) hm, Units.ext hc⟩
  · exact (a.ne_zero hz).elim

lemma faithful : Function.Injective (action e) := by
  have inj : Function.Injective (scalar e) := fun _ _ h => e.injective (Subtype.ext h)
  intro x y h; have eq := congrArg (fun a : MvPolynomial (Fin 2) F ≃ₐ[F] _ => a (X 0)) h
  change op e x (X 0) = op e y (X 0) at eq
  cases x with
  | r i => cases y with
    | r j => rw [op_r0, op_r0] at eq; exact congrArg r (inj (scaled_X eq).2)
    | sr j =>
      rw [op_r0, op_s0] at eq; exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (scaled_X eq).1)
  | sr i => cases y with
    | r j =>
      rw [op_s0, op_r0] at eq; exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (scaled_X eq).1)
    | sr j => rw [op_s0, op_s0] at eq; exact congrArg sr (inj (scaled_X eq).2)

private def label : DihedralGroup d → phases (Fin 2) F d 1 ⋊[permute] Equiv.Perm (Fin 2)
  | .r i => ⟨pair (e i).toMul, 1⟩
  | .sr i => ⟨pair (e (-i)).toMul, Equiv.swap 0 1⟩

private lemma realize (g : DihedralGroup d) : monomialAction (label e g) = action e g := by
  apply AlgEquiv.ext; intro p; rw [monomialAction_apply]; cases g <;> rfl

private lemma realize_inj : Function.Injective (monomialAction (I := Fin 2) (F := F)
    (d := d) (q := 1)) := by
  intro g h he
  have eq (i : Fin 2) := (monomialAction_X g i).symm.trans
    ((congrArg (fun a : MvPolynomial (Fin 2) F ≃ₐ[F] _ => a (X i)) he).trans (monomialAction_X h i))
  have ep : g.right = h.right := Equiv.ext fun i => (scaled_X (eq i)).1
  apply SemidirectProduct.ext _ ep; apply Subtype.ext; funext t
  obtain ⟨i, rfl⟩ := g.right.surjective t
  exact Subtype.ext ((scaled_X (eq i)).2.trans (by rw [ep]))

/-- **The two-coordinate product-one monomial group is dihedral.** When the phases contain
an element of order $d>0$, the group of pairs consisting of permitted phases and a permutation
of the two axes is isomorphic to the dihedral group of order $2d$. The rotations have
identity permutation, and the reflections have the coordinate transposition.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.7, printed p. 326, for the rank-two group.
The isomorphism in rotation and reflection coordinates is derived here. -/
@[no_expose] def groupIso :
    DihedralGroup d ≃* phases (Fin 2) F d 1 ⋊[permute] Equiv.Perm (Fin 2) := by
  let f : DihedralGroup d →* phases (Fin 2) F d 1 ⋊[permute] Equiv.Perm (Fin 2) := {
    toFun := label e
    map_one' := realize_inj (by rw [realize, map_one, map_one])
    map_mul' := fun a b => realize_inj (by rw [realize, map_mul, map_mul, realize, realize]) }
  refine MulEquiv.ofBijective f ⟨fun _ _ h => faithful e ?_, ?_⟩
  · exact (realize e _).symm.trans ((congrArg monomialAction h).trans (realize e _))
  · rintro ⟨a, π⟩; obtain ⟨c, rfl⟩ := pair_surj a
    obtain ⟨i, h⟩ := e.surjective (Additive.ofMul c)
    rcases twoPerm π with rfl | rfl
    · exact ⟨r i, SemidirectProduct.ext (congrArg pair (congrArg Additive.toMul h)) rfl⟩
    · refine ⟨sr (-i), SemidirectProduct.ext ?_ rfl⟩
      change pair (e (- -i)).toMul = pair c; rw [neg_neg, h]; rfl

lemma groupIso_action (g : DihedralGroup d) : monomialAction (groupIso e g) = action e g :=
  realize e g

lemma fixed_iff (p : MvPolynomial (Fin 2) F) : p ∈ fixed (Fin 2) F d 1 ↔
    ∀ g : DihedralGroup d, action e g p = p := by
  rw [invariant_iff]; constructor
  · intro h g; cases g <;> exact h _ _
  · intro h a π; obtain ⟨c, rfl⟩ := pair_surj a
    obtain ⟨i, hi⟩ := e.surjective (Additive.ofMul c)
    rcases twoPerm π with rfl | rfl
    · change substitute (pair c) 1 p = p
      rw [← show (e i).toMul = c from congrArg Additive.toMul hi]
      exact h (r i)
    · have H := h (sr (-i)); change substitute (pair (e (- -i)).toMul) (Equiv.swap 0 1) p = p at H
      simpa [hi] using H

end ConstrainedMonomial.Plane
