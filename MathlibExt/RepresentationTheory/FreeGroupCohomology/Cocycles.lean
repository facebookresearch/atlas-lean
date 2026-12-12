/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Tactic

/-!
# Free-generator coordinates for one-cocycles
-/

@[expose] public noncomputable section
open CategoryTheory groupCohomology
namespace FreeRegularCohomology
variable {S : Type} (A : Rep.{0} ℤ (FreeGroup S))

private def act : FreeGroup S →* MulAut (Multiplicative A) where
  toFun g := AddEquiv.toMultiplicative
    (LinearMap.GeneralLinearGroup.toLinearEquiv (A.ρ.asGroupHom g)).toAddEquiv
  map_one' := by ext x; change A.ρ 1 _ = _; simp
  map_mul' g h := by ext x; change A.ρ (g * h) _ = A.ρ g (A.ρ h _); rw [map_mul]; rfl

private def lift (v : S → A) : FreeGroup S →* (Multiplicative A ⋊[act A] FreeGroup S) :=
  FreeGroup.lift fun s => ⟨Multiplicative.ofAdd (v s), FreeGroup.of s⟩
private lemma right (v : S → A) (g : FreeGroup S) : (lift A v g).right = g := by
  have e : SemidirectProduct.rightHom.comp (lift A v) = MonoidHom.id _ :=
    FreeGroup.lift.symm.injective (by
      funext s; change (lift A v (FreeGroup.of s)).right = FreeGroup.of s
      rw [lift, FreeGroup.lift_apply_of])
  exact DFunLike.congr_fun e g

private def integrate (v : S → A) : cocycles₁ A :=
  ⟨fun g => (lift A v g).left.toAdd, (mem_cocycles₁_iff _).mpr fun g h => by
    rw [map_mul, SemidirectProduct.mul_left, right]; exact add_comm ..⟩

private def graph (z : cocycles₁ A) : FreeGroup S →* (Multiplicative A ⋊[act A] FreeGroup S) where
  toFun g := ⟨Multiplicative.ofAdd (z g), g⟩
  map_one' := SemidirectProduct.ext (cocycles₁_map_one z) rfl
  map_mul' g h := SemidirectProduct.ext (by
    change z (g * h) = z g + A.ρ g (z h)
    exact ((mem_cocycles₁_iff _).mp z.2 g h).trans (add_comm ..)) rfl

/-- **One-cocycles of a free group are determined freely on the generators.** For any
integral representation of the free group on $S$, evaluation on its distinguished generators
identifies the group of crossed homomorphisms with all $S$-indexed families of values.
No finiteness on the family or on the generating set is needed.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 5, printed p. 336, for regular coefficients on finite graphs. The coordinates
for arbitrary representations are derived here. -/
@[no_expose] def values : cocycles₁ A ≃+ (S → A) where
  toFun z s := z (FreeGroup.of s)
  map_add' _ _ := rfl
  invFun := integrate A
  right_inv v := funext fun s => by change (lift A v (FreeGroup.of s)).left.toAdd = _
                                    rw [lift, FreeGroup.lift_apply_of]; rfl
  left_inv z := by
    apply cocycles₁_ext; intro g
    have h := FreeGroup.lift_unique (graph A z) (fun _ => rfl) (x := g)
    exact (congrArg (fun t : (Multiplicative A ⋊[act A] FreeGroup S) => t.left.toAdd) h).symm

lemma values_apply (z : cocycles₁ A) (s : S) : values A z s = z (FreeGroup.of s) := by
  unfold values; rfl

abbrev principal : A →+ (S → A) := AddMonoidHom.pi fun s =>
  (A.ρ (FreeGroup.of s)).toAddMonoidHom - AddMonoidHom.id _

abbrev classes := (S → A) ⧸ (principal A).range
private def cycleClass : (S → A) →+ H1 A :=
  (H1π A).hom.toAddMonoidHom.comp (values A).symm.toAddMonoidHom

private lemma classKer : (cycleClass A).ker = (principal A).range := by
  ext v; change H1π A ((values A).symm v) = 0 ↔ ∃ x, principal A x = v
  rw [H1π_eq_zero_iff]; constructor
  · rintro ⟨x, h⟩; refine ⟨x, funext fun s => ?_⟩
    have e := congrFun h (FreeGroup.of s)
    exact e.trans ((values_apply A _ s).symm.trans (congrFun ((values A).apply_symm_apply v) s))
  · rintro ⟨x, rfl⟩; refine ⟨x, ?_⟩
    let z : cocycles₁ A := ⟨(d₀₁ A) x, d₀₁_apply_mem_cocycles₁ x⟩
    have e : values A z = principal A x := funext fun s => values_apply A z s
    exact congrArg Subtype.val ((values A).symm_apply_eq.mpr e.symm).symm

/-- **First cohomology of a free group is a quotient of generator values.** With values in
an integral representation $M$, two families on the generators determine the same class
exactly when their difference is $(s m-m)_{s\in S}$ for a single $m\in M$. The quotient
is the first cohomology of the inhomogeneous group cochain complex.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 5, printed p. 336, for regular coefficients. The arbitrary-representation quotient
is derived here. -/
@[no_expose] def classIso : classes A ≃+ H1 A :=
  (QuotientAddGroup.quotientAddEquivOfEq (classKer A).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (cycleClass A) (fun z =>
      H1_induction_on z fun y => ⟨values A y, by change H1π A ((values A).symm _) = _;
                                                  rw [AddEquiv.symm_apply_apply]⟩))

lemma class_read (z : cocycles₁ A) : classIso A (QuotientAddGroup.mk (values A z)) = H1π A z := by
  change (cycleClass A) (values A z) = _; change H1π A ((values A).symm _) = _
  rw [AddEquiv.symm_apply_apply]

end FreeRegularCohomology
