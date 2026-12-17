/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SingleAdjunctionCoefficientIsoUnits
public import MathlibExt.Algebra.Homology.HomologicalComplex.CoefficientIsoComposition
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
**Negative coefficients on integer singles and a nilpotent loop.**

In the category of \(\mathbb Z\)-modules, the identity coefficient
functor has the natural automorphism with component \(-1_M\) at a
module \(M\). Its inverse is the same component, and its component
on \(\mathbb Z\) sends \(1\) to \(-1\). Native inverse cycles and
opcycles comparisons therefore recover signed single-complex readers.
The examples include an integer-indexed single and a one-index loop
with \(d(a,b)=(b,0)\) on \(\mathbb Z^2\). The loop differential is
nonzero and satisfies \(d^2=0\); its cycles inclusion and opcycles
projection detect the signs. A horizontal composite of two negative
coefficient isomorphisms acts trivially on the inverse comparisons.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.CoefficientIsoExamples

local notation "I" => (𝟭 (ModuleCat ℤ))

attribute [local instance] CategoryTheory.Functor.cyclesComparison_isIso_of_preservesKernel
attribute [local instance] CategoryTheory.Functor.opcyclesComparison_isIso_of_preservesCokernel

/-- **The negative integer coefficient isomorphism.**
For every \(\mathbb Z\)-module \(M\), the component is \(-1_M\).
Naturality follows from additivity of composition, and the square of
 each component is \(1_M\).
Source: derived here. -/
def negativeIntegerCoefficientIso : I ≅ I where
  hom :=
    { app := fun M => -𝟙 M
      naturality := by
        intro M N f
        change f ≫ (-𝟙 N) = (-𝟙 M) ≫ f
        simp only [Preadditive.comp_neg, Preadditive.neg_comp,
          Category.comp_id, Category.id_comp] }
  inv :=
    { app := fun M => -𝟙 M
      naturality := by
        intro M N f
        change f ≫ (-𝟙 N) = (-𝟙 M) ≫ f
        simp only [Preadditive.comp_neg, Preadditive.neg_comp,
          Category.comp_id, Category.id_comp] }
  hom_inv_id := by
    apply NatTrans.ext'
    funext M
    change (-𝟙 M) ≫ (-𝟙 M) = 𝟙 M
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, neg_neg]
  inv_hom_id := by
    apply NatTrans.ext'
    funext M
    change (-𝟙 M) ≫ (-𝟙 M) = 𝟙 M
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, neg_neg]

/-- **The integer module.**
This is \(\mathbb Z\) with its standard \(\mathbb Z\)-module structure.
Source: derived here. -/
abbrev integerModule : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- **The nonidentity component on integers.**
The forward component of the negative coefficient isomorphism at
\(\mathbb Z\) sends \(1\) to \(-1\).
Source: derived here. -/
lemma negativeIntegerCoefficientIso_hom_one :
    (negativeIntegerCoefficientIso.hom.app integerModule).hom (1 : ℤ) = -1 := rfl

/-- **The inverse component on integers.**
The inverse coefficient component also sends \(1\) to \(-1\).
Source: derived here. -/
lemma negativeIntegerCoefficientIso_inv_one :
    (negativeIntegerCoefficientIso.inv.app integerModule).hom (1 : ℤ) = -1 := rfl

/-- **The negative coefficient isomorphism is nonidentity.**
Its component on \(\mathbb Z\), evaluated at \(1\), differs from the
component of the identity natural isomorphism.
Source: derived here. -/
lemma negativeIntegerCoefficientIso_ne_refl :
    negativeIntegerCoefficientIso ≠ Iso.refl I := by
  intro h
  have h' := congrArg
    (fun e : I ≅ I => (e.hom.app integerModule).hom (1 : ℤ)) h
  change (-1 : ℤ) = 1 at h'
  exact (by decide : (-1 : ℤ) ≠ 1) h'

/-- **The signed inverse cycles comparison.**
For a complex \(K\) of \(\mathbb Z\)-modules, its negative
coefficient complex map followed by the inverse cycles comparison for
 the identity coefficient functor equals the negative of that inverse.
The identity functor preserves the actual outgoing kernel diagram.
Source: derived here. -/
@[reassoc]
lemma negativeIntegerCoefficient_cyclesComparison_inv
    {ι : Type*} (c : ComplexShape ι) (i : ι) (K : HomologicalComplex (ModuleCat ℤ) c) :
    cyclesMap ((negativeIntegerCoefficientIso.hom.mapHomologicalComplex c).app K) i ≫
        inv (I.cyclesComparison c i K) = -inv (I.cyclesComparison c i K) := by
  simpa only [negativeIntegerCoefficientIso, Preadditive.comp_neg, Category.comp_id] using
    I.cyclesComparison_inv_natIso_hom c i negativeIntegerCoefficientIso K

/-- **The signed inverse opcycles comparison.**
For \(K\), the inverse opcycles comparison followed by the negative
coefficient opcycles map equals the negative of that inverse. The
identity functor preserves the actual incoming cokernel diagram.
Source: derived here. -/
@[reassoc]
lemma negativeIntegerCoefficient_opcyclesComparison_inv
    {ι : Type*} (c : ComplexShape ι) (i : ι) (K : HomologicalComplex (ModuleCat ℤ) c) :
    inv (I.opcyclesComparison c i K) ≫
        opcyclesMap ((negativeIntegerCoefficientIso.hom.mapHomologicalComplex c).app K) i =
      -inv (I.opcyclesComparison c i K) := by
  simpa only [negativeIntegerCoefficientIso, Preadditive.neg_comp, Category.id_comp] using
    (I.opcyclesComparison_inv_natIso_hom c i negativeIntegerCoefficientIso K).symm

/-- **The signed native mapped-single cycles reader.**
Let \(f : \operatorname{single}_i A \to K\). Read its image under the
identity coefficient functor, apply the negative coefficient cycles
map, and apply the inverse cycles comparison. The result is the
negative of the original native reader.
Source: derived here. -/
@[reassoc]
lemma negativeIntegerCoefficient_fromSingleCyclesEquiv
    {ι : Type*} [DecidableEq ι] (c : ComplexShape ι) (i : ι)
    (A : ModuleCat ℤ) (K : HomologicalComplex (ModuleCat ℤ) c)
    (f : (single (ModuleCat ℤ) c i).obj A ⟶ K) :
    fromSingleCyclesEquiv (ModuleCat ℤ) c i A ((I.mapHomologicalComplex c).obj K)
        ((singleMapHomologicalComplex I c i).inv.app A ≫ (I.mapHomologicalComplex c).map f) ≫
        cyclesMap ((negativeIntegerCoefficientIso.hom.mapHomologicalComplex c).app K) i ≫
          inv (I.cyclesComparison c i K) =
      -fromSingleCyclesEquiv (ModuleCat ℤ) c i A K f := by
  rw [← fromSingleCyclesEquiv_map I c i A K f]
  rw [Category.assoc, negativeIntegerCoefficient_cyclesComparison_inv c i K]
  simp [Category.assoc, Preadditive.comp_neg]

/-- **The signed native mapped-single opcycles reader.**
Let \(f : K \to \operatorname{single}_i A\). Apply the inverse
opcycles comparison, then the negative coefficient opcycles map, and
 then read the mapped morphism. The result is the negative of the
original native reader.
Source: derived here. -/
@[reassoc]
lemma negativeIntegerCoefficient_toSingleOpcyclesEquiv
    {ι : Type*} [DecidableEq ι] (c : ComplexShape ι) (i : ι)
    (A : ModuleCat ℤ) (K : HomologicalComplex (ModuleCat ℤ) c)
    (f : K ⟶ (single (ModuleCat ℤ) c i).obj A) :
    inv (I.opcyclesComparison c i K) ≫
        opcyclesMap ((negativeIntegerCoefficientIso.hom.mapHomologicalComplex c).app K) i ≫
          (toSingleOpcyclesEquiv (ModuleCat ℤ) c i ((I.mapHomologicalComplex c).obj K) A).symm
            ((I.mapHomologicalComplex c).map f ≫ (singleMapHomologicalComplex I c i).hom.app A) =
      -(toSingleOpcyclesEquiv (ModuleCat ℤ) c i K A).symm f := by
  rw [toSingleOpcyclesEquiv_symm_map I c i A K f]
  rw [← Category.assoc, negativeIntegerCoefficient_opcyclesComparison_inv c i K]
  simp [Category.assoc, Preadditive.neg_comp]

/-- **Signed inverse transport of the native single-cycles unit.**
For \(A\), the native unit followed by the single-complex comparison,
 the negative coefficient cycles map, and the inverse cycles comparison
recovers the negative of the native unit.
Source: derived here. -/
@[reassoc]
lemma negativeIntegerCoefficient_singleCyclesUnit
    {ι : Type*} [DecidableEq ι] (c : ComplexShape ι) (i : ι) (A : ModuleCat ℤ) :
    (singleCyclesAdjunction (ModuleCat ℤ) c i).unit.app A ≫
        cyclesMap ((singleMapHomologicalComplex I c i).inv.app A) i ≫
          cyclesMap ((negativeIntegerCoefficientIso.hom.mapHomologicalComplex c).app
            ((single (ModuleCat ℤ) c i).obj A)) i ≫
              inv (I.cyclesComparison c i ((single (ModuleCat ℤ) c i).obj A)) =
      -(singleCyclesAdjunction (ModuleCat ℤ) c i).unit.app A := by
  rw [← Category.assoc, ← singleCyclesAdjunction_unit_map_comparison I c i A]
  rw [Category.assoc,
    negativeIntegerCoefficient_cyclesComparison_inv c i ((single (ModuleCat ℤ) c i).obj A)]
  simp [Category.assoc, Preadditive.comp_neg]

/-- **Signed inverse transport of the native opcycles-single counit.**
For \(A\), apply the inverse comparison at its single complex, the
negative coefficient opcycles map, and the native single-complex map
 and counit. The result is the negative of the native counit.
Source: derived here. -/
@[reassoc]
lemma negativeIntegerCoefficient_opcyclesSingleCounit
    {ι : Type*} [DecidableEq ι] (c : ComplexShape ι) (i : ι) (A : ModuleCat ℤ) :
    inv (I.opcyclesComparison c i ((single (ModuleCat ℤ) c i).obj A)) ≫
        opcyclesMap ((negativeIntegerCoefficientIso.hom.mapHomologicalComplex c).app
          ((single (ModuleCat ℤ) c i).obj A)) i ≫
          opcyclesMap ((singleMapHomologicalComplex I c i).hom.app A) i ≫
            (opcyclesSingleAdjunction (ModuleCat ℤ) c i).counit.app A =
      -(opcyclesSingleAdjunction (ModuleCat ℤ) c i).counit.app A := by
  rw [← Category.assoc,
    negativeIntegerCoefficient_opcyclesComparison_inv c i ((single (ModuleCat ℤ) c i).obj A)]
  rw [Preadditive.neg_comp, opcyclesSingleAdjunction_counit_map_inv I c i A]
  rfl

/-- **The integer-indexed single complex.**
This is the native single complex on \(\mathbb Z\) at index \(0\)
for the downward complex shape on \(\mathbb Z\).
Source: derived here. -/
abbrev integerSingleComplex : HomologicalComplex (ModuleCat ℤ) (ComplexShape.down ℤ) :=
  (single (ModuleCat ℤ) (ComplexShape.down ℤ) (0 : ℤ)).obj integerModule

/-- **Negative coefficients at the integer single.**
The signed inverse unit identity applies at index \(0\) of the native
integer-indexed single on \(\mathbb Z\).
Source: derived here. -/
lemma integerSingle_negative_unit :
    (singleCyclesAdjunction (ModuleCat ℤ) (ComplexShape.down ℤ) (0 : ℤ)).unit.app integerModule ≫
        cyclesMap ((singleMapHomologicalComplex I (ComplexShape.down ℤ) (0 : ℤ)).inv.app
          integerModule) (0 : ℤ) ≫
          cyclesMap
            ((negativeIntegerCoefficientIso.hom.mapHomologicalComplex (ComplexShape.down ℤ)).app
            integerSingleComplex) (0 : ℤ) ≫
            inv (I.cyclesComparison (ComplexShape.down ℤ) (0 : ℤ) integerSingleComplex) =
      -(singleCyclesAdjunction (ModuleCat ℤ) (ComplexShape.down ℤ) (0 : ℤ)).unit.app
        integerModule :=
  negativeIntegerCoefficient_singleCyclesUnit (ComplexShape.down ℤ) (0 : ℤ) integerModule

/-- **The integer plane.**
This is \(\mathbb Z^2\) with its standard module structure.
Source: derived here. -/
abbrev integerPlane : ModuleCat ℤ := ModuleCat.of ℤ (ℤ × ℤ)

/-- **The first-coordinate inclusion.**
The map \(\mathbb Z \to \mathbb Z^2\) is \(a \mapsto (a,0)\).
Source: derived here. -/
abbrev integerLoopFirst : integerModule ⟶ integerPlane :=
  ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)

/-- **The second-coordinate projection.**
The map \(\mathbb Z^2 \to \mathbb Z\) is \((a,b) \mapsto b\).
Source: derived here. -/
abbrev integerLoopSecond : integerPlane ⟶ integerModule :=
  ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)

/-- **The nilpotent loop differential.**
On \(\mathbb Z^2\), the differential is \(d(a,b)=(b,0)\).
Source: derived here. -/
abbrev integerLoopDifferential : integerPlane ⟶ integerPlane :=
  ModuleCat.ofHom ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ))

/-- **The loop differential squares to zero.**
Applying \(d(a,b)=(b,0)\) twice gives \((0,0)\).
Source: derived here. -/
lemma integerLoopDifferential_sq : integerLoopDifferential ≫ integerLoopDifferential = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- **The differential is nonzero.**
Its value on \((0,1)\) has first coordinate \(1\).
Source: derived here. -/
lemma integerLoopDifferential_ne_zero : integerLoopDifferential ≠ 0 := by
  intro h
  have h' := congrArg
    (fun f : integerPlane ⟶ integerPlane => (f.hom ((0, 1) : ℤ × ℤ)).1) h
  change (1 : ℤ) = 0 at h'
  exact (by decide : (1 : ℤ) ≠ 0) h'

/-- **The first inclusion is a cycle.**
For \(a\), applying the differential to \((a,0)\) gives zero.
Source: derived here. -/
lemma integerLoopFirst_differential : integerLoopFirst ≫ integerLoopDifferential = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- **The second projection kills the differential.**
The second coordinate of \(d(a,b)=(b,0)\) is zero.
Source: derived here. -/
lemma integerLoopDifferential_second : integerLoopDifferential ≫ integerLoopSecond = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- **The native one-index nilpotent loop complex.**
The shape is the reflexive shape on \(\mathrm{PUnit}\), every term is
\(\mathbb Z^2\), and the differential is \(d(a,b)=(b,0)\).
Source: derived here. -/
abbrev integerLoopComplex : HomologicalComplex (ModuleCat ℤ) (ComplexShape.refl PUnit) where
  X _ := integerPlane
  d _ _ := integerLoopDifferential
  shape i j hij := by
    cases i
    cases j
    exact False.elim (hij rfl)
  d_comp_d' _ _ _ _ _ := integerLoopDifferential_sq

/-- **The native single-source morphism for the loop cycle.**
The first inclusion defines a map from the single on \(\mathbb Z\)
to the nilpotent loop because it is killed by the outgoing differential.
Source: derived here. -/
abbrev integerLoopFromSingle :
    (single (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit).obj integerModule ⟶
      integerLoopComplex :=
  mkHomFromSingle (K := integerLoopComplex) (j := PUnit.unit) integerLoopFirst
    (fun _ _ => integerLoopFirst_differential)

/-- **The native single-target morphism for the loop opcycle.**
The second projection defines a map from the loop to the single on
\(\mathbb Z\) because it kills the incoming differential.
Source: derived here. -/
abbrev integerLoopToSingle :
    integerLoopComplex ⟶
      (single (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit).obj integerModule :=
  mkHomToSingle (K := integerLoopComplex) (j := PUnit.unit) integerLoopSecond
    (fun _ _ => integerLoopDifferential_second)

/-- **The native loop cycles reader.**
Reading the first inclusion gives \(\mathbb Z \to Z_*(K)\) for the
 one-index loop \(K\).
Source: derived here. -/
abbrev integerLoopCycle : integerModule ⟶ integerLoopComplex.cycles PUnit.unit :=
  fromSingleCyclesEquiv (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit
    integerModule integerLoopComplex integerLoopFromSingle

/-- **The native loop opcycles reader.**
Reading the second projection gives \(\operatorname{Op}_*(K) \to
\mathbb Z\) for the one-index loop \(K\).
Source: derived here. -/
abbrev integerLoopOpcycle : integerLoopComplex.opcycles PUnit.unit ⟶ integerModule :=
  (toSingleOpcyclesEquiv (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit
    integerLoopComplex integerModule).symm integerLoopToSingle

/-- **The cycles inclusion detects the loop reader.**
The loop cycles reader followed by the native cycles inclusion is the
first-coordinate inclusion.
Source: derived here. -/
@[reassoc]
lemma integerLoopCycle_iCycles :
    integerLoopCycle ≫ integerLoopComplex.iCycles PUnit.unit = integerLoopFirst := by
  simp only [integerLoopCycle, integerLoopFromSingle, fromSingleCyclesEquiv_apply_iCycles,
    mkHomFromSingle_f, Iso.inv_hom_id_assoc]

/-- **The opcycles projection detects the loop reader.**
The native opcycles projection followed by the loop opcycles reader is
 the second-coordinate projection.
Source: derived here. -/
@[reassoc]
lemma pOpcycles_integerLoopOpcycle :
    integerLoopComplex.pOpcycles PUnit.unit ≫ integerLoopOpcycle = integerLoopSecond := by
  simp only [integerLoopOpcycle, integerLoopToSingle, pOpcycles_toSingleOpcyclesEquiv_symm,
    mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The first loop inclusion is nonzero.**
Its value on \(1\) has first coordinate \(1\).
Source: derived here. -/
lemma integerLoopFirst_ne_zero : integerLoopFirst ≠ 0 := by
  intro h
  have h' := congrArg
    (fun f : integerModule ⟶ integerPlane => (f.hom (1 : ℤ)).1) h
  change (1 : ℤ) = 0 at h'
  exact (by decide : (1 : ℤ) ≠ 0) h'

/-- **The second loop projection is nonzero.**
Its value on \((0,1)\) is \(1\).
Source: derived here. -/
lemma integerLoopSecond_ne_zero : integerLoopSecond ≠ 0 := by
  intro h
  have h' := congrArg
    (fun f : integerPlane ⟶ integerModule => f.hom ((0, 1) : ℤ × ℤ)) h
  change (1 : ℤ) = 0 at h'
  exact (by decide : (1 : ℤ) ≠ 0) h'

/-- **The loop cycles reader is nonzero.**
Composing it with the cycles inclusion gives the nonzero first inclusion.
Source: derived here. -/
lemma integerLoopCycle_ne_zero : integerLoopCycle ≠ 0 := by
  intro h
  apply integerLoopFirst_ne_zero
  rw [← integerLoopCycle_iCycles, h]
  simp

/-- **The loop opcycles reader is nonzero.**
Precomposing it with the opcycles projection gives the nonzero second projection.
Source: derived here. -/
lemma integerLoopOpcycle_ne_zero : integerLoopOpcycle ≠ 0 := by
  intro h
  apply integerLoopSecond_ne_zero
  rw [← pOpcycles_integerLoopOpcycle, h]
  simp

/-- **Negative inverse coefficients on the loop cycles reader.**
The mapped native single-source reader for the nilpotent loop, followed
by the negative coefficient cycles map and inverse comparison, equals
 the negative of its nonzero native cycles reader.
Source: derived here. -/
lemma integerLoop_negative_cycles_reader :
    fromSingleCyclesEquiv (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit integerModule
        ((I.mapHomologicalComplex (ComplexShape.refl PUnit)).obj integerLoopComplex)
        ((singleMapHomologicalComplex I (ComplexShape.refl PUnit) PUnit.unit).inv.app
          integerModule ≫
          (I.mapHomologicalComplex (ComplexShape.refl PUnit)).map integerLoopFromSingle) ≫
        cyclesMap
          ((negativeIntegerCoefficientIso.hom.mapHomologicalComplex (ComplexShape.refl PUnit)).app
          integerLoopComplex) PUnit.unit ≫
          inv (I.cyclesComparison (ComplexShape.refl PUnit) PUnit.unit integerLoopComplex) =
      -integerLoopCycle :=
  negativeIntegerCoefficient_fromSingleCyclesEquiv (ComplexShape.refl PUnit) PUnit.unit
    integerModule integerLoopComplex integerLoopFromSingle

/-- **Negative inverse coefficients on the loop opcycles reader.**
The inverse comparison, negative coefficient opcycles map, and mapped
native single-target reader give the negative of the nonzero native
opcycles reader of the nilpotent loop.
Source: derived here. -/
lemma integerLoop_negative_opcycles_reader :
    inv (I.opcyclesComparison (ComplexShape.refl PUnit) PUnit.unit integerLoopComplex) ≫
        opcyclesMap
          ((negativeIntegerCoefficientIso.hom.mapHomologicalComplex (ComplexShape.refl PUnit)).app
          integerLoopComplex) PUnit.unit ≫
          (toSingleOpcyclesEquiv (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit
            ((I.mapHomologicalComplex (ComplexShape.refl PUnit)).obj integerLoopComplex)
              integerModule).symm
            ((I.mapHomologicalComplex (ComplexShape.refl PUnit)).map integerLoopToSingle ≫
              (singleMapHomologicalComplex I (ComplexShape.refl PUnit) PUnit.unit).hom.app
                integerModule) =
      -integerLoopOpcycle :=
  negativeIntegerCoefficient_toSingleOpcyclesEquiv (ComplexShape.refl PUnit) PUnit.unit
    integerModule integerLoopComplex integerLoopToSingle

/-- **Horizontal cancellation of negative cycles coefficients.**
For any complex \(K\), horizontally composing two negative integer
coefficient isomorphisms acts as the identity on the inverse cycles
comparison for the composite identity coefficient functor.
Source: derived here. -/
lemma negativeIntegerCoefficient_horizontal_cycles
    {ι : Type*} (c : ComplexShape ι) (i : ι) (K : HomologicalComplex (ModuleCat ℤ) c) :
    cyclesMap (((isoWhiskerRight negativeIntegerCoefficientIso I ≪≫
        isoWhiskerLeft I negativeIntegerCoefficientIso).hom.mapHomologicalComplex c).app K) i ≫
        inv ((I ⋙ I).cyclesComparison c i K) = inv ((I ⋙ I).cyclesComparison c i K) := by
  simpa only [negativeIntegerCoefficientIso, Functor.id_map, Category.assoc,
    Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Category.comp_id, neg_neg] using
    I.cyclesComparison_inv_natIso_horizontal_hom c i I
      negativeIntegerCoefficientIso negativeIntegerCoefficientIso K

/-- **Horizontal cancellation of negative opcycles coefficients.**
The same horizontal composite acts as the identity after the inverse
opcycles comparison for the composite identity coefficient functor.
Source: derived here. -/
lemma negativeIntegerCoefficient_horizontal_opcycles
    {ι : Type*} (c : ComplexShape ι) (i : ι) (K : HomologicalComplex (ModuleCat ℤ) c) :
    inv ((I ⋙ I).opcyclesComparison c i K) ≫
        opcyclesMap (((isoWhiskerRight negativeIntegerCoefficientIso I ≪≫
          isoWhiskerLeft I negativeIntegerCoefficientIso).hom.mapHomologicalComplex c).app K) i =
      inv ((I ⋙ I).opcyclesComparison c i K) := by
  simpa only [negativeIntegerCoefficientIso, Functor.id_map, Category.assoc,
    Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Category.comp_id, neg_neg] using
    (I.opcyclesComparison_inv_natIso_horizontal_hom c i I
      negativeIntegerCoefficientIso negativeIntegerCoefficientIso K).symm

end HomologicalComplex.CoefficientIsoExamples
