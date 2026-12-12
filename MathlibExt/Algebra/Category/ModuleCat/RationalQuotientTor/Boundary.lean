/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RationalQuotientTor.Coefficients
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact
public import MathlibExt.Algebra.Category.ModuleCat.FlatTensorAcyclic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic

/-!
# The connecting map for rational quotient coefficients
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.LeftDerivedDelta
open scoped TensorProduct nonZeroDivisors
namespace ModuleCat.RationalQuotientTor
variable (A : ModuleCat.{0} ℤ)

abbrev rightZero (X : ModuleCat.{0} ℤ) :=
  (((tensoringLeft (ModuleCat.{0} ℤ)).obj A).leftDerivedZeroIsoSelf).app X

/-- **The first Tor boundary for rational quotient coefficients takes values in the group.**
For an abelian group $A$, the coefficient sequence $0\to\mathbb Z\to\mathbb Q\to
\mathbb Q/\mathbb Z\to0$ gives a connecting homomorphism from first Tor with $\mathbb Q/\mathbb Z$
to $A$. The degree-zero target is identified by $A\otimes\mathbb Z\to A$, $a\otimes n\mapsto na$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 2, printed p. 267, for the torsion calculation. The displayed choice of map
is the connecting map used here. -/
def boundary : ((Tor (ModuleCat.{0} ℤ) 1).obj A).obj (ModuleCat.of ℤ (AddCircle (1 : ℚ))) ⟶ A :=
  LDdelta ((tensoringLeft _).obj A) 0 coefficientRow coefficient_exact ≫
    (rightZero A (ModuleCat.of ℤ ℤ)).hom ≫ (ρ_ A).hom

private lemma ratFlat : Module.Flat ℤ (ModuleCat.of ℤ ℚ) := IsLocalization.flat ℚ ℤ⁰

lemma boundary_injective : Function.Injective (boundary A) := by
  let T := (tensoringLeft (ModuleCat.{0} ℤ)).obj A
  have : Module.Flat ℤ (ModuleCat.of ℤ ℚ) := ratFlat
  have hz : IsZero ((T.leftDerived 1).obj coefficientRow.X₂) :=
    ModuleCat.FlatTensorAcyclic.isZero_leftDerived_obj ℤ A (ModuleCat.of ℤ ℚ) 0
  obtain ⟨w, he⟩ := LDexact_C T 0 coefficientRow coefficient_exact
  have : Mono (LDdelta T 0 coefficientRow coefficient_exact) := he.mono_g (hz.eq_of_src _ _)
  exact (ρ_ A).toLinearEquiv.injective.comp ((rightZero A _).toLinearEquiv.injective.comp
    ((ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (LDdelta T 0 _ coefficient_exact))))

private lemma rational_square (x : (((tensoringLeft (ModuleCat.{0} ℤ)).obj A).leftDerived 0).obj
    coefficientRow.X₁) : (rightZero A coefficientRow.X₂).hom
      ((((tensoringLeft _).obj A).leftDerived 0).map coefficientRow.f x) =
    (ρ_ A).hom ((rightZero A coefficientRow.X₁).hom x) ⊗ₜ[ℤ] (1 : ℚ) := by
  let T := (tensoringLeft (ModuleCat.{0} ℤ)).obj A
  have hn := ConcreteCategory.congr_hom (T.leftDerivedZeroIsoSelf.hom.naturality coefficientRow.f) x
  apply hn.trans
  change (A ◁ includeInt) ((rightZero A coefficientRow.X₁).hom x) = _
  generalize (rightZero A coefficientRow.X₁).hom x = z
  obtain ⟨a, rfl⟩ := (ρ_ A).toLinearEquiv.symm.surjective z
  change (A ◁ includeInt) (a ⊗ₜ[ℤ] (1 : ℤ)) = _
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply];
  change a ⊗ₜ[ℤ] (1 : ℚ) = (ρ_ A).hom ((ρ_ A).inv a) ⊗ₜ[ℤ] (1 : ℚ)
  rw [show (ρ_ A).hom ((ρ_ A).inv a) = a from (ρ_ A).toLinearEquiv.apply_symm_apply a]

lemma range_boundary : (boundary A).hom.range = Submodule.torsion ℤ A := by
  ext a; constructor
  · rintro ⟨x, rfl⟩; apply (tmul_one_zero_iff ..).mp
    obtain ⟨w, _⟩ := LDexact_A ((tensoringLeft _).obj A) 0 coefficientRow coefficient_exact
    have e := ConcreteCategory.congr_hom w x
    exact (rational_square A _).symm.trans ((congrArg (rightZero A coefficientRow.X₂).hom e).trans
      (map_zero _))
  · intro ha
    let U := rightZero A coefficientRow.X₁ ≪≫ ρ_ A
    let x := U.inv a
    have hx : U.hom x = a := U.toLinearEquiv.apply_symm_apply a
    have ht := (tmul_one_zero_iff A a).mpr ha
    obtain ⟨_, he⟩ := LDexact_A ((tensoringLeft _).obj A) 0 coefficientRow coefficient_exact
    have hz : (((tensoringLeft _).obj A).leftDerived 0).map coefficientRow.f x = 0 := by
      apply (rightZero A coefficientRow.X₂).toLinearEquiv.injective
      exact (rational_square A x).trans (by
        change U.hom x ⊗ₜ[ℤ] (1 : ℚ) = _; rw [hx, ht, map_zero]; rfl)
    obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp he x hz
    exact ⟨v, (congrArg U.hom hv).trans hx⟩

/-- **First Tor with the rational numbers modulo the integers is the torsion subgroup.**
For every abelian group $A$, the connecting map gives an isomorphism from
$\operatorname{Tor}^{\mathbb Z}_1(A,\mathbb Q/\mathbb Z)$ onto the subgroup of elements
annihilated by a nonzero integer. No finite-generation or decomposition hypothesis is needed.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 2, printed p. 267. -/
def torsionEquiv : ((Tor (ModuleCat.{0} ℤ) 1).obj A).obj (ModuleCat.of ℤ (AddCircle (1 : ℚ))) ≃+
    Submodule.torsion ℤ A := by
  let f := (boundary A).hom.codRestrict (Submodule.torsion ℤ A) fun x =>
    range_boundary A ▸ (LinearMap.mem_range_self _ x)
  exact AddEquiv.ofBijective f.toAddMonoidHom ⟨fun x y h =>
    boundary_injective A (congrArg Subtype.val h), fun a => by
      have ha : a.val ∈ (boundary A).hom.range := (range_boundary A).symm ▸ a.property
      obtain ⟨x, hx⟩ := ha
      exact ⟨x, Subtype.ext hx⟩⟩

lemma torsionEquiv_val (x) : (torsionEquiv A x).val = boundary A x := by unfold torsionEquiv; rfl

end ModuleCat.RationalQuotientTor
