/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.ConnectedShapeCoefficientReconstruction
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Data.Int.Init

/-!
# Actual dual-chain coefficient reconstruction and integer controls

The native down shape has proved loop exclusion and zigzag connectedness. Its native
coefficient extension is therefore bijective without an assumed equivalence. On the
actual unbounded zero-differential integer chain complex, coefficients two and three
are distinct nonzero maps with their exact scalar values.

No zero object, product, original-functor fullness, K-injectivity, or replacement claim is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.NatTrans

private theorem downShape_no_loops : ∀ i : ℤ, ¬ (ComplexShape.down ℤ).Rel i i := by
  intro i h
  change i + 1 = i at h
  have h' : i + 1 = i + 0 := by simpa only [add_zero] using h
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (add_left_cancel h')

private theorem downShape_from_zero (q : ℤ) :
    Relation.EqvGen (ComplexShape.down ℤ).Rel 0 q := by
  refine Int.induction_on (motive := fun q => Relation.EqvGen (ComplexShape.down ℤ).Rel 0 q)
    q ?_ ?_ ?_
  · exact Relation.EqvGen.refl 0
  · intro i ih
    apply Relation.EqvGen.trans (0 : ℤ) (i : ℤ) ((i : ℤ) + 1) ih
    exact Relation.EqvGen.symm ((i : ℤ) + 1) (i : ℤ)
      (Relation.EqvGen.rel ((i : ℤ) + 1) (i : ℤ) (by rfl))
  · intro i ih
    apply Relation.EqvGen.trans (0 : ℤ) (-(i : ℤ)) (-(i : ℤ) - 1) ih
    apply Relation.EqvGen.rel (-(i : ℤ)) (-(i : ℤ) - 1)
    change (-(i : ℤ) - 1) + 1 = -(i : ℤ)
    exact sub_add_cancel _ _

private theorem downShape_connected (i j : ℤ) :
    Relation.EqvGen (ComplexShape.down ℤ).Rel i j :=
  Relation.EqvGen.trans i 0 j (Relation.EqvGen.symm 0 i (downShape_from_zero i))
    (downShape_from_zero j)

section General

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- Let independently universe-indexed `C,D` have zero morphisms and `F,G : C ⥤ D`
preserve zero. Their actual readers on integer-indexed chain complexes admit the native
coefficient equivalence
\(\mathrm{Nat}(F,G)\cong\mathrm{Nat}(H_F^{down},H_G^{down})\).
The down-shape no-loop and zigzag conditions are proved from its native relation
`j+1=i`. The original inverse coefficient is the constant-test value at degree zero.

Source: constructed here from native down-shape data and proved connected reconstruction. -/
def mapChainComplexEquiv :
    (F ⟶ G) ≃
      (F.mapHomologicalComplex (ComplexShape.down ℤ) ⟶
        G.mapHomologicalComplex (ComplexShape.down ℤ)) :=
  mapHomologicalComplexConnectedEquiv (ComplexShape.down ℤ)
    (by exact downShape_no_loops) 0 (by exact downShape_connected)

/-- In the same independently universe-indexed zero-morphism setting with `F,G` preserving
zero, any actual transformation `θ` between the native down-shape readers has its original
coefficient in every degree:
\((\theta_K)^i=(E^{-1}(\theta))_{K^i}:F(K^i)\to G(K^i)\).
This holds for arbitrary unbounded chain complexes and uses the constructed inverse.

Source: derived here from proved connected-shape component recovery. -/
theorem mapChainComplexEquiv_component
    (θ : F.mapHomologicalComplex (ComplexShape.down ℤ) ⟶
      G.mapHomologicalComplex (ComplexShape.down ℤ))
    (K : HomologicalComplex C (ComplexShape.down ℤ)) (i : ℤ) :
    (θ.app K).f i = (mapChainComplexEquiv.symm θ).app (K.X i) := by
  exact connectedShapeCoefficient_component (ComplexShape.down ℤ) downShape_no_loops 0
    downShape_connected θ K i

end General

/-- In `C = ModuleCat.{0} ℤ`, this actual down-shape complex has the regular integer module
in every degree and every differential zero. Its indices range over all integers.

Source: constructed here with the proved constant zero-differential functor. -/
def integerZeroDifferentialChainComplex :
    HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) :=
  constantZeroDifferential (ComplexShape.down ℤ) (ModuleCat.of ℤ ℤ)

/-- For `C = ModuleCat.{0} ℤ`, identity reader `F`, its native down-shape reader `H`, and
the actual unbounded regular integer chain complex `J`, the coefficient `n • 𝟙 F` gives
the original stage map \(S_n:H(J)\to H(J)\). It is the existing native forward
transformation evaluated on the actual complex, not a prescribed outcome map.

Source: constructed here from native natural-transform extension. -/
def integerChainCoefficient (n : ℕ) :
    ((𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℤ)).obj
        integerZeroDifferentialChainComplex ⟶
      ((𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℤ)).obj
        integerZeroDifferentialChainComplex :=
  ((n • 𝟙 (𝟭 (ModuleCat.{0} ℤ))).mapHomologicalComplex (ComplexShape.down ℤ)).app
    integerZeroDifferentialChainComplex

private def integerChainCoefficientAddMonoidHom :
    ((𝟭 (ModuleCat.{0} ℤ)) ⟶ (𝟭 (ModuleCat.{0} ℤ))) →+
      (((𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℤ)).obj
          integerZeroDifferentialChainComplex ⟶
        ((𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℤ)).obj
          integerZeroDifferentialChainComplex) where
  toFun α := (α.mapHomologicalComplex (ComplexShape.down ℤ)).app integerZeroDifferentialChainComplex
  map_zero' := rfl
  map_add' := by intro α β; rfl

private def integerChainFunctorEvaluation :
    ((𝟭 (ModuleCat.{0} ℤ)) ⟶ (𝟭 (ModuleCat.{0} ℤ))) →+ ℤ where
  toFun α := (α.app (ModuleCat.of ℤ ℤ)).hom (1 : ℤ)
  map_zero' := rfl
  map_add' := by intro α β; rfl

private theorem integerChainCoefficient_evaluation (n : ℕ) :
    ((integerChainCoefficient n).f 0).hom (1 : ℤ) = (n : ℤ) := by
  change integerChainFunctorEvaluation (n • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) = (n : ℤ)
  rw [map_nsmul]
  change n • (1 : ℤ) = (n : ℤ)
  simp [nsmul_eq_mul]

/-- For the actual unbounded zero-differential regular integer chain complex `J` and
native identity down-shape reader `H`, the native coefficient has its exact stage value:
\(S_n=n\,\mathrm{id}_{H(J)}:H(J)\to H(J)\).

Source: derived here from the actual forward assignment's additive components. -/
theorem integerChainCoefficient_value (n : ℕ) :
    integerChainCoefficient n = n • 𝟙 _ := by
  change integerChainCoefficientAddMonoidHom (n • 𝟙 (𝟭 (ModuleCat.{0} ℤ))) = n • 𝟙 _
  rw [map_nsmul]
  have hid : integerChainCoefficientAddMonoidHom (𝟙 (𝟭 (ModuleCat.{0} ℤ))) = 𝟙 _ := by
    ext i
    rfl
  rw [hid]

/-- For the actual unbounded regular integer chain complex `J` and native identity
down-shape reader, the original stage coefficients retain every natural integer scalar:
\(S_n=S_m\Longrightarrow n=m\). The actual degree-zero value at `1` reads the scalar.

Source: derived here from native component evaluation. -/
theorem integerChainCoefficient_injective : Function.Injective integerChainCoefficient := by
  intro n m h
  have he := congrArg (fun f :
    ((𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℤ)).obj
        integerZeroDifferentialChainComplex ⟶
      ((𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.down ℤ)).obj
        integerZeroDifferentialChainComplex => (f.f 0).hom (1 : ℤ)) h
  rw [integerChainCoefficient_evaluation n, integerChainCoefficient_evaluation m] at he
  exact congrArg Int.toNat he

/-- In `C = ModuleCat.{0} ℤ`, on the actual unbounded zero-differential regular chain
complex and native identity down-shape reader, coefficients two and three have values
`S₂ = 2 • 𝟙`, `S₃ = 3 • 𝟙`, and are both nonzero and distinct. Thus the dual-chain
reconstruction has a genuine nonzero integer consumer.

Source: derived here from the actual stage values and scalar injectivity. -/
theorem integerChainCoefficient_two_three_controls :
    integerChainCoefficient 2 = (2 : ℕ) • 𝟙 _ ∧
      integerChainCoefficient 3 = (3 : ℕ) • 𝟙 _ ∧
      integerChainCoefficient 2 ≠ 0 ∧ integerChainCoefficient 3 ≠ 0 ∧
      integerChainCoefficient 2 ≠ integerChainCoefficient 3 := by
  have hz : integerChainCoefficient 0 = 0 := by rw [integerChainCoefficient_value]; simp
  refine ⟨integerChainCoefficient_value 2, integerChainCoefficient_value 3, ?_, ?_, ?_⟩
  · intro h
    exact (by decide : (2 : ℕ) ≠ 0) (integerChainCoefficient_injective (h.trans hz.symm))
  · intro h
    exact (by decide : (3 : ℕ) ≠ 0) (integerChainCoefficient_injective (h.trans hz.symm))
  · intro h
    exact (by decide : (2 : ℕ) ≠ 3) (integerChainCoefficient_injective h)

end CategoryTheory.NatTrans
