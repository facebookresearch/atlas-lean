/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.LocalCoefficientSystem.Circle.Norm
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-!
# Descent from lifted cells to one marked fibre
-/

public noncomputable section
namespace CellularTopology.CircleMonodromy
variable {A : Type} [AddCommGroup A] (T : A ≃ₗ[ℤ] A)

abbrev relation : (ℤ →₀ A) →ₗ[ℤ] (ℤ →₀ A) :=
  (shift - Finsupp.mapRange.addMonoidHom T.toAddMonoidHom).toIntLinearMap
abbrev balanced := (ℤ →₀ A) ⧸ (relation T).range
abbrev mark (i : ℤ) (a : A) : balanced T := Submodule.Quotient.mk (Finsupp.single i a)

lemma mark_succ (i : ℤ) (a : A) : mark T (i + 1) a = mark T i (T a) := by
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨Finsupp.single i a, ?_⟩
  simp [relation, shift, Finsupp.mapRange.addMonoidHom_apply]

lemma mark_orbit (i : ℤ) (a : A) : mark T i a = mark T 0 ((T ^ i) a) := by
  induction i using Int.induction_on generalizing a with
  | zero => simp
  | succ i ih => rw [mark_succ, ih, zpow_add_one]; rfl
  | pred i ih =>
    have h := mark_succ T (-(i : ℤ)-1) (T.symm a)
    rw [sub_add_cancel, T.apply_symm_apply, ih] at h
    rw [← h, zpow_sub, zpow_one]; rfl

private lemma killed : (relation T).range ≤ (evalAtZero T).toIntLinearMap.ker := by
  rintro _ ⟨x, rfl⟩
  suffices (evalAtZero T).comp (relation T).toAddMonoidHom = 0 from DFunLike.congr_fun this x
  apply Finsupp.addHom_ext; intro i a
  change evalAtZero T (shift (Finsupp.single i a) - _) = 0
  rw [map_sub]; simp [shift, evalAtZero, zpow_add_one, Finsupp.mapRange.addMonoidHom_apply]

/-- **Balanced cellular chains on one orbit of the line identify with one fibre.**
For forward transport $T$, the balanced chain group has relations $[i+1,a]=[i,Ta]$.
Its coordinate sends $[i,a]$ to $T^i a$; the inverse puts a coefficient on the chosen lift
at zero. In this coordinate the lifted edge boundary on fibre $a$ is $Ta-a$.

Source: Derived here for the cellular model of the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 1, printed p. 336, with the balanced-chain construction on p. 328. The marked
identification for arbitrary monodromy is derived here. -/
def balancedEquiv : balanced T ≃+ A := by
  let f := (relation T).range.liftQ (evalAtZero T).toIntLinearMap (killed T)
  refine { f.toAddMonoidHom with invFun := mark T 0, right_inv := ?_, left_inv := ?_ }
  · intro x; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (relation T).range x
    let g : A →+ balanced T := (relation T).range.mkQ.toAddMonoidHom.comp (Finsupp.singleAddHom 0)
    suffices h : g.comp (evalAtZero T) = (relation T).range.mkQ.toAddMonoidHom from
      DFunLike.congr_fun h x
    apply Finsupp.addHom_ext; intro i a
    change mark T 0 (evalAtZero T (Finsupp.single i a)) = mark T i a
    rw [eval_single, mark_orbit T i a]
  · intro a; change evalAtZero T (Finsupp.single 0 a) = a; rw [eval_single, zpow_zero]; rfl

lemma balanced_read (i : ℤ) (a : A) : balancedEquiv T (mark T i a) = (T ^ i) a := by
  unfold balancedEquiv; exact eval_single ..

-- A lifted cochain is recorded by its values on the free generators. The deck action on its
-- values is inverse to the forward transport used to identify the balanced chain fibres.
def cochains : AddSubgroup (ℤ → A) where
  carrier := {f | ∀ i, f (i + 1) = T.symm (f i)}
  zero_mem' := fun _ => (map_zero _).symm
  add_mem' := fun hx hy i => (congrArg₂ (· + ·) (hx i) (hy i)).trans (map_add _ _ _).symm
  neg_mem' := fun hx i => (congrArg Neg.neg (hx i)).trans (map_neg _ _).symm

private lemma orbit_succ (i : ℤ) (a : A) : (T.symm ^ (i + 1)) a = T.symm ((T.symm ^ i) a) := by
  rw [add_comm i 1, zpow_add, zpow_one]; rfl

def cochainEquiv : cochains T ≃+ A where
  toFun f := f.val 0
  invFun a := ⟨fun i => (T.symm ^ i) a, fun i => orbit_succ T i a⟩
  left_inv f := by
    apply Subtype.ext; funext i; change (T.symm ^ i) (f.val 0) = f.val i
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => rw [orbit_succ, ih, f.property]
    | pred i ih =>
      apply T.symm.injective
      rw [← orbit_succ, ← f.property (-(i : ℤ)-1), sub_add_cancel, ih]
  right_inv a := by simp
  map_add' _ _ := rfl

lemma backward_coboundary (z : cochains T) :
    z.val (-1) - z.val 0 = stepMap T (cochainEquiv T z) := by
  have h := z.property (-1); change z.val 0 = T.symm (z.val (-1)) at h
  change _ = T (z.val 0) - z.val 0
  rw [h, T.apply_symm_apply]

end CellularTopology.CircleMonodromy
