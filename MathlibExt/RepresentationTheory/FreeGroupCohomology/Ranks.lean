/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.FreeGroupCohomology.NormalForm
public import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic

/-!
# Rank of first cohomology for a finite rose
-/

@[expose] public noncomputable section
open scoped MonoidAlgebra
open groupCohomology
namespace FreeRegularCohomology
variable {S : Type} (s : S)
abbrev Labels := Base S ⊕ (Σ _ : Other s, FreeGroup S)

/-- **Marked lines and the remaining oriented edges index a cohomology basis.** For a
finite alphabet $S$ with a marked generator, first group cohomology with integral regular
coefficients is the free abelian group on the marked lines and all edges in the other positive
generator directions. Every cohomology class has finite support in this basis.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 5, printed p. 336. This basis of the group in degree one is derived here. -/
def basisForm [Finite S] : H1 (Rep.leftRegular ℤ (FreeGroup S)) ≃+ (Labels s →₀ ℤ) := by
  classical
  letI : Fintype (Other s) := Fintype.ofFinite _
  let a : (Other s → ℤ[FreeGroup S]) ≃+ (∀ _ : Other s, FreeGroup S →₀ ℤ) :=
    AddEquiv.piCongrRight fun _ => MonoidAlgebra.coeffAddEquiv
  exact (regularIso s).trans (((AddEquiv.refl _).prodCongr
    (a.trans Finsupp.sigmaFinsuppAddEquivPiFinsupp.symm)).trans
      Finsupp.sumFinsuppAddEquivProdFinsupp.symm)

private lemma uniqueBase [Unique S] (b : Base S) : b.1 = 1 := by
  have h := FreeGroup.equivIntOfUnique.symm_apply_apply b.1
  change FreeGroup.of (default : S) ^ FreeGroup.equivIntOfUnique b.1 = b.1 at h
  have hh := congrArg height h; rw [height_pow, b.2] at hh; simpa [hh] using h.symm

/-- **First integral regular cohomology in free rank one is infinite cyclic.**
For the free group on a singleton, its first cohomology with coefficients in the left
regular integral group ring is additively isomorphic to the integers.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 5, printed p. 336, in terms of a finite connected graph of rank one. -/
@[no_expose] def rankOne [Unique S] : H1 (Rep.leftRegular ℤ (FreeGroup S)) ≃+ ℤ := by
  let b : Labels (default : S) := .inl ⟨1, by change (heightHom 1).toAdd = 0; rw [map_one]; rfl⟩
  have hb : ∀ a, a = b := by
    intro a; cases a with
    | inl p => exact congrArg Sum.inl (Subtype.ext (uniqueBase p))
    | inr q => exact (q.1.2 (Subsingleton.elim ..)).elim
  letI : Subsingleton (Labels (default : S)) := ⟨fun x y => (hb x).trans (hb y).symm⟩
  exact (basisForm (default : S)).trans (Finsupp.uniqueLinearEquiv ℤ ℤ b).toAddEquiv

/-- **In rank one the marked integer is the sum of the coefficients at the generator.**
To read a regular degree-one class of the infinite cyclic group, evaluate its crossed
homomorphism on the positive generator and then apply the group-ring augmentation. Thus
the cocycle taking the generator to the identity basis element gives the integer one.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 5, printed p. 336, for the infinite cyclic answer. The marked formula is derived
here. -/
lemma rankOne_read [Unique S] (z : cocycles₁ (Rep.leftRegular ℤ (FreeGroup S))) :
    rankOne (H1π _ z) =
    (MonoidAlgebra.lift ℤ ℤ (FreeGroup S) 1) (z (FreeGroup.of default)) := by
  let b : Base S := ⟨1, by change (heightHom 1).toAdd = 0; rw [map_one]; rfl⟩
  change (basisForm (default : S) (H1π _ z)) (Sum.inl b) = _
  unfold basisForm; rw [AddEquiv.trans_apply, AddEquiv.trans_apply]
  rw [Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl]
  change (regularIso (default : S) (H1π _ z)).1 b = _
  rw [regular_read]; change orbitSum (default : S) (values _ z default) b = _
  rw [values_apply]
  have h : (Finsupp.lapply (R := ℤ) b).toAddMonoidHom.comp (orbitSum (default : S)) =
      (MonoidAlgebra.lift ℤ ℤ (FreeGroup S) 1).toAddMonoidHom := by
    apply point_ext; intro g
    change orbitSum (default : S) (point g) b = _
    rw [orbitSum, extend_point, show foot (default : S) g = b from Subtype.ext (uniqueBase _)]
    simp [point]
  exact DFunLike.congr_fun h _

/-- **First integral regular cohomology in higher finite free rank is countably free.**
For a free group on a finite set with at least two generators, its first cohomology with
left regular integral coefficients is additively isomorphic to a direct sum of countably
infinitely many copies of the integers, not their direct product.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 5, printed p. 336, in terms of a finite connected graph of rank greater than one. -/
@[no_expose] def higherRank [Finite S] [Nontrivial S] :
    H1 (Rep.leftRegular ℤ (FreeGroup S)) ≃+ (ℕ →₀ ℤ) := by
  classical
  let t := Classical.choose (exists_ne s)
  have ht : t ≠ s := Classical.choose_spec (exists_ne s)
  have : Countable (FreeGroup S) := Function.Injective.countable (f := FreeGroup.toWord (α := S))
    FreeGroup.toWord_injective
  let f (i : ℤ) : Labels s := .inr ⟨⟨t, ht⟩, FreeGroup.of s ^ i⟩
  have hi : Function.Injective f := by
    intro i j e
    have he := congrArg (fun p : Labels s => p.elim (fun _ => 0) (fun q => height q.2)) e
    simpa [f, height_pow] using he
  letI : Infinite (Labels s) := Infinite.of_injective f hi
  exact (basisForm s).trans (Finsupp.domCongr (Classical.choice
    (nonempty_equiv_of_countable (α := Labels s) (β := ℕ))))

/-- **A free group of positive rank has no invariants in its integral regular module.**
For a nonempty generating set, zeroth cohomology with coefficients in the integral group
ring is zero: a finite function invariant under translation by a marked generator vanishes.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 5, printed p. 336. Finiteness of the generating set is unnecessary here. -/
lemma degreeZero [Nonempty S] : Subsingleton (H0 (Rep.leftRegular ℤ (FreeGroup S))) := by
  let s := Classical.choice ‹Nonempty S›
  have hu : ∀ x : (Rep.leftRegular ℤ (FreeGroup S)).ρ.invariants, x.1 = 0 := by
    intro x
    have d : D s x.1 = 0 := sub_eq_zero.mpr (x.2 (FreeGroup.of s))
    exact (primitive_D s x.1).symm.trans ((congrArg (primitive s) d).trans (map_zero _))
  let _ : Subsingleton ↥(Rep.leftRegular ℤ (FreeGroup S)).ρ.invariants :=
    ⟨fun x y => Subtype.ext ((hu x).trans (hu y).symm)⟩
  exact (H0Iso (Rep.leftRegular ℤ (FreeGroup S))).toLinearEquiv.injective.subsingleton

end FreeRegularCohomology
