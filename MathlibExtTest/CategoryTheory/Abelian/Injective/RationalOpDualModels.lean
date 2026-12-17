/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.OpZeroEdgeCoefficients
public import MathlibExtTest.CategoryTheory.Abelian.Injective.NatRationalModels

/-!
# **Rational source and coefficient values through op duality**

Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$,
$D=\operatorname{ModuleCat}^{1}(\mathbb Q)$ and $U:C\to D$ be universe lift. The
actual self resolution family $P_M$ is concentrated in degree zero; its dual is
the native projective resolution in $C^{\mathrm{op}}$. The already-defined maps
$f_2,f_3:\mathbb Q\to\mathbb Q$ and coefficient transformations $\tau_2,\tau_3:U\to U$
are multiplication by two and three.

The new degree-zero chart $e:U\mathbb Q\cong
(L_0U^{\mathrm{op}})^{\mathrm{unop}}(\mathbb Q)$ is earned from injectivity and the
canonical ordinary op duality. Both the dual source map of $f_2$ and the dual
coefficient map of $\tau_2$ carry the charted value $3$ to the charted value $6$.
The dual coefficient map is therefore not the identity. The composite of the
two actual dual coefficients reads multiplication by six, and higher-degree
dual derived objects vanish by the native injective-point theorem.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.InjectiveResolution.Selected
open CategoryTheory.InjectiveResolution.Selected.Dual

namespace MathlibExtTest.RationalOpDualModels

open MathlibExtTest.InjectiveNatRationalModels

local instance actualProjectiveDuals : HasProjectiveResolutions Cᵒᵖ :=
  Dual.hasProjectiveResolutions selfFamily

/-- **Actual rational dual degree-zero chart.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 For $U:C\to D$ above and
$X=\mathbb Q$, injectivity gives an actual isomorphism
$e:UX\cong(L_0U^{\mathrm{op}})^{\mathrm{unop}}X$.

Source: derived here. -/
def zeroChart : U.obj X ≅ (U.op.leftDerived 0).unop.obj X :=
  injectivePointOpZeroIso U X

/-- **Actual dual scalar-two coefficient.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 The original nonidentity
$\tau_2:U\to U$ induces an endomorphism $a_2$ of the unop left-derived
degree-zero object, with its original scalar coefficient order.

Source: derived here. -/
def dualTwo : (U.op.leftDerived 0).unop.obj X ⟶ (U.op.leftDerived 0).unop.obj X :=
  ((NatTrans.leftDerived twoCoefficient.op 0).unop).app X

/-- **Actual dual scalar-three coefficient.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 The original $\tau_3:U\to U$
induces $a_3$ on the same actual dual derived object.

Source: derived here. -/
def dualThree : (U.op.leftDerived 0).unop.obj X ⟶ (U.op.leftDerived 0).unop.obj X :=
  ((NatTrans.leftDerived threeCoefficient.op 0).unop).app X

/-- **Opposite source descent retains its original value.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 For the actual
self resolution of $X=\mathbb Q$, the unop degree-zero component of the dual
descent of $f_2^{\mathrm{op}}$ sends $3$ to $6$.

Source: derived here. -/
theorem dualSourceTwo_value :
    ((Dual.cochainMap selfFamily (scale 2).op).f 0).unop (3 : ℚ) = (6 : ℚ) := by
  change (Selected.cochainMap selfFamily (scale 2)).f 0 (3 : ℚ) = (6 : ℚ)
  exact originalTwo_value

/-- **Mapped opposite source retains independent universes.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 Applying
$U^{\mathrm{op}}$ to the actual dual source descent, then unop, sends
$\uparrow3$ to $\uparrow6$ in $\operatorname{ModuleCat}^{1}(\mathbb Q)$.

Source: derived here. -/
theorem mappedDualSourceTwo_value :
    ((((U.op.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (Dual.cochainMap selfFamily (scale 2).op)).f 0).unop).hom (ULift.up (3 : ℚ)) =
        ULift.up (6 : ℚ) := by
  change (((U.mapHomologicalComplex (ComplexShape.up ℕ)).map
    (Selected.cochainMap selfFamily (scale 2))).f 0).hom (ULift.up (3 : ℚ)) =
      ULift.up (6 : ℚ)
  exact mappedTwo_value

/-- **Actual opposed coefficient retains scalar two.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 Opposing the original
$\tau_2$ on the self cocomplex and then unop reads the actual value
$\uparrow3\mapsto\uparrow6$.

Source: derived here. -/
theorem dualCoefficientTwo_value :
    ((((twoCoefficient.op.mapHomologicalComplex (ComplexShape.down ℕ)).app
      (Dual.resolution selfFamily (op X)).complex).f 0).unop).hom (ULift.up (3 : ℚ)) =
        ULift.up (6 : ℚ) := by
  change (twoCoefficient.app X).hom (ULift.up (3 : ℚ)) = ULift.up (6 : ℚ)
  exact twoCoefficient_value

/-- **Actual dual coefficient readout.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 The earned degree-zero chart
conjugates $a_2$ to the original component $\tau_{2,X}$.

Source: derived here. -/
theorem zeroChart_two : zeroChart.hom ≫ dualTwo ≫ zeroChart.inv = twoCoefficient.app X :=
  injectivePointOpZeroIso_coefficient twoCoefficient X

/-- **Dual derived scalar-two value.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 Under the earned actual chart,
$a_2$ sends the lifted rational value $3$ to $6$.

Source: derived here. -/
theorem dualDerivedTwo_value :
    zeroChart.inv.hom (dualTwo.hom (zeroChart.hom.hom (ULift.up (3 : ℚ)))) =
      ULift.up (6 : ℚ) := by
  have h := ConcreteCategory.congr_hom zeroChart_two (ULift.up (3 : ℚ))
  exact h.trans twoCoefficient_value

/-- **Nonidentity dual derived coefficient.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 The actual dual coefficient
$a_2$ is not the identity, as the charted rational value $1$ is sent to $2$.

Source: derived here. -/
theorem dualTwo_ne_id : dualTwo ≠ 𝟙 _ := by
  intro h
  have e := zeroChart_two
  simp only [h, Category.id_comp, Category.comp_id, Iso.hom_inv_id] at e
  have h' := ConcreteCategory.congr_hom e (ULift.up (1 : ℚ))
  have h'' := congrArg ULift.down h'
  change (1 : ℚ) = 2 * 1 at h''
  norm_num at h''

/-- **Actual dual source map readout.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 The original source multiplication
$f_2:X\to X$ is retained by the earned degree-zero chart as
$e^{-1}(L_0U^{\mathrm{op}})^{\mathrm{unop}}(f_2)e=U(f_2)$.

Source: derived here. -/
theorem zeroChart_sourceTwo :
    zeroChart.hom ≫ (U.op.leftDerived 0).unop.map (scale 2) ≫ zeroChart.inv =
      U.map (scale 2) := by
  have h := toUnopLeftDerivedZero_naturality U (scale 2)
  change U.map (scale 2) ≫ zeroChart.hom =
    zeroChart.hom ≫ (U.op.leftDerived 0).unop.map (scale 2) at h
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Dual derived source value.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 The actual dual derived source map of
$f_2$ carries the charted $\uparrow3$ to the charted $\uparrow6$.

Source: derived here. -/
theorem dualDerivedSourceTwo_value :
    zeroChart.inv.hom (((U.op.leftDerived 0).unop.map (scale 2)).hom
      (zeroChart.hom.hom (ULift.up (3 : ℚ)))) = ULift.up (6 : ℚ) := by
  have h := ConcreteCategory.congr_hom zeroChart_sourceTwo (ULift.up (3 : ℚ))
  refine h.trans ?_
  apply ULift.ext
  change (2 : ℚ) * 3 = 6
  norm_num

/-- **Actual dual composite coefficient readout.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 The earned chart
conjugates the actual composite $a_2\,;a_3$ to
$\tau_{2,X}\,;\tau_{3,X}$, preserving the original coefficient order.

Source: derived here. -/
theorem zeroChart_two_three :
    zeroChart.hom ≫ (dualTwo ≫ dualThree) ≫ zeroChart.inv =
      (twoCoefficient ≫ threeCoefficient).app X := by
  have h := injectivePointOpZeroIso_coefficient (twoCoefficient ≫ threeCoefficient) X
  simpa only [NatTrans.op_comp, NatTrans.leftDerived_comp, NatTrans.unop_comp,
    NatTrans.comp_app] using! h

/-- **Actual dual composite rational value.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 The dual coefficient
composite sends the charted $\uparrow1$ to the charted $\uparrow6$.

Source: derived here. -/
theorem dualComposite_value :
    zeroChart.inv.hom ((dualTwo ≫ dualThree).hom
      (zeroChart.hom.hom (ULift.up (1 : ℚ)))) = ULift.up (6 : ℚ) := by
  have h := ConcreteCategory.congr_hom zeroChart_two_three (ULift.up (1 : ℚ))
  exact h.trans coefficientComposite_value

/-- **Self-model independence of ordinary duality.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 The three computation
charts on the actual self resolution give the existing canonical right-derived
op isomorphism in every natural-number degree.

Source: derived here. -/
theorem selfReader_eq_canonical (n : ℕ) :
    givenOpIso U (selfFamily X) n = U.rightDerivedOpIsoApp n X :=
  givenOpIso_eq_main U (selfFamily X) n

/-- **Choice-independent rational given reader.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 The actual self and
canonical injective resolutions of $X$ give the same ordinary op comparison.

Source: derived here. -/
theorem rationalReader_choice (n : ℕ) :
    givenOpIso U (selfFamily X) n = givenOpIso U (canonicalFamily X) n :=
  givenOpIso_eq U (selfFamily X) (canonicalFamily X) n

/-- **Actual dual source/family square.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 The original opposite family
comparison retains the actual scalar-two source map on the self and canonical
projective dual families.

Source: derived here. -/
theorem dualFamily_two_square :
    (Dual.models canonicalFamily).map (scale 2).op ≫
        (Dual.comparison selfFamily canonicalFamily).hom.app (op X) =
      (Dual.comparison selfFamily canonicalFamily).hom.app (op X) ≫
        (Dual.models selfFamily).map (scale 2).op :=
  Dual.comparisonComponent_naturality selfFamily canonicalFamily (scale 2).op

/-- **Higher dual derived objects vanish.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$,
$U:C\to D$ be universe lift, and $X=\mathbb Q$. The actual families $P,Q$ are the self and
canonical injective resolutions, respectively.

 The actual rational object $X$
is injective; native higher right-derived vanishing and the existing ordinary
op comparison therefore make $(L_{n+1}U^{\mathrm{op}})^{\mathrm{unop}}X$ zero.

Source: derived here. -/
theorem higherDual_isZero (n : ℕ) : IsZero ((U.op.leftDerived (n + 1)).unop.obj X) :=
  (U.isZero_rightDerived_obj_injective_succ n X).of_iso (U.rightDerivedOpIsoApp (n + 1) X).symm

example : ((Dual.cochainMap selfFamily (scale 2).op).f 0).unop (3 : ℚ) = (6 : ℚ) :=
  dualSourceTwo_value
example : ((((U.op.mapHomologicalComplex (ComplexShape.down ℕ)).map
    (Dual.cochainMap selfFamily (scale 2).op)).f 0).unop).hom (ULift.up (3 : ℚ)) =
      ULift.up (6 : ℚ) := mappedDualSourceTwo_value
example : ((((twoCoefficient.op.mapHomologicalComplex (ComplexShape.down ℕ)).app
    (Dual.resolution selfFamily (op X)).complex).f 0).unop).hom (ULift.up (3 : ℚ)) =
      ULift.up (6 : ℚ) := dualCoefficientTwo_value
example : zeroChart.hom ≫ dualTwo ≫ zeroChart.inv = twoCoefficient.app X := zeroChart_two
example : zeroChart.inv.hom (dualTwo.hom (zeroChart.hom.hom (ULift.up (3 : ℚ)))) =
    ULift.up (6 : ℚ) := dualDerivedTwo_value
example : dualTwo ≠ 𝟙 _ := dualTwo_ne_id
example : zeroChart.hom ≫ (U.op.leftDerived 0).unop.map (scale 2) ≫ zeroChart.inv =
    U.map (scale 2) := zeroChart_sourceTwo
example : zeroChart.inv.hom (((U.op.leftDerived 0).unop.map (scale 2)).hom
    (zeroChart.hom.hom (ULift.up (3 : ℚ)))) = ULift.up (6 : ℚ) := dualDerivedSourceTwo_value
example : zeroChart.hom ≫ (dualTwo ≫ dualThree) ≫ zeroChart.inv =
    (twoCoefficient ≫ threeCoefficient).app X := zeroChart_two_three
example : zeroChart.inv.hom ((dualTwo ≫ dualThree).hom
    (zeroChart.hom.hom (ULift.up (1 : ℚ)))) = ULift.up (6 : ℚ) := dualComposite_value
example (n : ℕ) : givenOpIso U (selfFamily X) n = U.rightDerivedOpIsoApp n X :=
  selfReader_eq_canonical n
example (n : ℕ) : givenOpIso U (selfFamily X) n = givenOpIso U (canonicalFamily X) n :=
  rationalReader_choice n
example : (Dual.models canonicalFamily).map (scale 2).op ≫
    (Dual.comparison selfFamily canonicalFamily).hom.app (op X) =
    (Dual.comparison selfFamily canonicalFamily).hom.app (op X) ≫
      (Dual.models selfFamily).map (scale 2).op := dualFamily_two_square
example (n : ℕ) : IsZero ((U.op.leftDerived (n + 1)).unop.obj X) := higherDual_isZero n

end MathlibExtTest.RationalOpDualModels
