/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalModelsCoherence
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosRefinementFunctorCriterion
public import MathlibExtTest.CategoryTheory.Limits.Shapes.NativeRoosEvenIntegerCofinalControls

/-!
# Genuine integer cofinal-model and additive-functor exchange controls

The original doubling tower has a genuine nonzero even-model homology class.
Actual native even/triple model comparisons retain this class and compose up
to finite homotopy. The original triple-to-even bonding coefficient has a
nonsurjective component while its native Roos cochain map is a constructed
homotopy equivalence. Every additive coefficient functor satisfies the
actual exchange square and the comparison quasi-isomorphism criterion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe uD vD

namespace NativeRoosIntegerModelExchangeControls

open CofinalIntegerCokernel (tower evenIndex even_monotone even_cofinal tripleIndex
  triple_monotone triple_cofinal even_le_triple refinementCoefficient)
open NativeRoosEvenIntegerCofinalControls (selectedNativeClass selectedNativeClass_nonzero)

/-- **Actual even-to-triple native equivalence for the original doubling tower.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and the tower $A_n=\mathbb Z$
with bond $2$. Put $r(n)=2n$, $s(n)=3n$ and $\beta:s^*A\to r^*A$ for its bonding coefficient.
Let $m_{r,s}=e_r^{-1};e_s$ use the actual cofinal equivalences,
$\eta=H^1(m_{r,s})$, $\xi_r\ne0$ the published even-model class and $\xi_s=\eta(\xi_r)$.

The actual native equivalence $\mathcal R_{r^*A}\simeq\mathcal R_{s^*A}$
has forward map $m_{r,s}$ through the original complex.

Source: derived here.
-/
def evenTripleEquiv :
    HomotopyEquiv (originalRoosComplex (even_monotone.functor.op ⋙ tower))
      (originalRoosComplex (triple_monotone.functor.op ⋙ tower)) :=
  nativeRoosCofinalModelsEquiv tower evenIndex tripleIndex even_monotone triple_monotone
    even_cofinal triple_cofinal

/-- **The original triple-to-even coefficient is not surjective in degree one.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and the tower $A_n=\mathbb Z$
with bond $2$. Put $r(n)=2n$, $s(n)=3n$ and $\beta:s^*A\to r^*A$ for its bonding coefficient.
Let $m_{r,s}=e_r^{-1};e_s$ use the actual cofinal equivalences,
$\eta=H^1(m_{r,s})$, $\xi_r\ne0$ the published even-model class and $\xi_s=\eta(\xi_r)$.

The original component $\beta_1=2:\mathbb Z\to\mathbb Z$ is not surjective.
This concerns the bonding coefficient, not its map on Roos homology.

Source: derived here.
-/
theorem original_refinement_component_not_surjective :
    ¬ Function.Surjective (refinementCoefficient.app (op 1)).hom :=
  CofinalIntegerCokernel.refinementCoefficient_one_not_surjective

/-- **The actual nonsurjective integer refinement has a native Roos homotopy equivalence.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and the tower $A_n=\mathbb Z$
with bond $2$. Put $r(n)=2n$, $s(n)=3n$ and $\beta:s^*A\to r^*A$ for its bonding coefficient.
Let $m_{r,s}=e_r^{-1};e_s$ use the actual cofinal equivalences,
$\eta=H^1(m_{r,s})$, $\xi_r\ne0$ the published even-model class and $\xi_s=\eta(\xi_r)$.

The actual map $\mathcal R(\beta):\mathcal R_{s^*A}\to\mathcal R_{r^*A}$
is the forward map of a constructed native homotopy equivalence.

Source: derived here.
-/
def refinementEquiv :
    HomotopyEquiv (originalRoosComplex (triple_monotone.functor.op ⋙ tower))
      (originalRoosComplex (even_monotone.functor.op ⋙ tower)) :=
  nativeRoosCofinalRefinementHomotopyEquiv tower evenIndex tripleIndex
    even_monotone triple_monotone even_cofinal triple_cofinal even_le_triple

/-- **Actual native refinement equivalence retains the original integer coefficient.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and the tower $A_n=\mathbb Z$
with bond $2$. Put $r(n)=2n$, $s(n)=3n$ and $\beta:s^*A\to r^*A$ for its bonding coefficient.
Let $m_{r,s}=e_r^{-1};e_s$ use the actual cofinal equivalences,
$\eta=H^1(m_{r,s})$, $\xi_r\ne0$ the published even-model class and $\xi_s=\eta(\xi_r)$.

The actual forward map of that constructed refinement equivalence is literally
$\mathcal R(\beta)$ for the original integer bonding coefficient.

Source: derived here.
-/
theorem refinementEquiv_hom :
    refinementEquiv.hom = originalRoosComplexMap refinementCoefficient := rfl

/-- **Actual degree-one homology Iso between the even and triple integer models.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and the tower $A_n=\mathbb Z$
with bond $2$. Put $r(n)=2n$, $s(n)=3n$ and $\beta:s^*A\to r^*A$ for its bonding coefficient.
Let $m_{r,s}=e_r^{-1};e_s$ use the actual cofinal equivalences,
$\eta=H^1(m_{r,s})$, $\xi_r\ne0$ the published even-model class and $\xi_s=\eta(\xi_r)$.

The actual native equivalence yields the chosen degree-one Iso
$\eta:H^1\mathcal R_{r^*A}\cong H^1\mathcal R_{s^*A}$.

Source: derived here.
-/
def evenTripleHomologyIso :
    (originalRoosComplex (even_monotone.functor.op ⋙ tower)).homology 1 ≅
      (originalRoosComplex (triple_monotone.functor.op ⋙ tower)).homology 1 :=
  evenTripleEquiv.toHomologyIso 1

/-- **Actual nonzero triple-model class transported from the original even-model class.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and the tower $A_n=\mathbb Z$
with bond $2$. Put $r(n)=2n$, $s(n)=3n$ and $\beta:s^*A\to r^*A$ for its bonding coefficient.
Let $m_{r,s}=e_r^{-1};e_s$ use the actual cofinal equivalences,
$\eta=H^1(m_{r,s})$, $\xi_r\ne0$ the published even-model class and $\xi_s=\eta(\xi_r)$.

Define the actual triple-model class $\xi_s=\eta(\xi_r)$ from the published
nonzero even-model class, without altering its original representative.

Source: derived here.
-/
def tripleNativeClass :
    (originalRoosComplex (triple_monotone.functor.op ⋙ tower)).homology 1 :=
  evenTripleHomologyIso.hom.hom selectedNativeClass

/-- **The actual triple-model native class is nonzero.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and the tower $A_n=\mathbb Z$
with bond $2$. Put $r(n)=2n$, $s(n)=3n$ and $\beta:s^*A\to r^*A$ for its bonding coefficient.
Let $m_{r,s}=e_r^{-1};e_s$ use the actual cofinal equivalences,
$\eta=H^1(m_{r,s})$, $\xi_r\ne0$ the published even-model class and $\xi_s=\eta(\xi_r)$.

The actual class $\xi_s\ne0$ follows by applying $\eta^{-1}$ and using $\xi_r\ne0$.

Source: derived here.
-/
theorem tripleNativeClass_nonzero : tripleNativeClass ≠ 0 := by
  intro h
  have hi := congrArg (fun q => evenTripleHomologyIso.inv.hom q) h
  have hreturn :
      evenTripleHomologyIso.inv.hom (evenTripleHomologyIso.hom.hom selectedNativeClass) =
        selectedNativeClass := by
    have hi' := congrArg (fun q => q.hom selectedNativeClass) evenTripleHomologyIso.hom_inv_id
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using hi'
  apply selectedNativeClass_nonzero
  simpa only [tripleNativeClass, hreturn, map_zero] using hi

/-- **The actual even/triple homology inverse returns the original nonzero class.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and the tower $A_n=\mathbb Z$
with bond $2$. Put $r(n)=2n$, $s(n)=3n$ and $\beta:s^*A\to r^*A$ for its bonding coefficient.
Let $m_{r,s}=e_r^{-1};e_s$ use the actual cofinal equivalences,
$\eta=H^1(m_{r,s})$, $\xi_r\ne0$ the published even-model class and $\xi_s=\eta(\xi_r)$.

The actual inverse map satisfies $\eta^{-1}(\xi_s)=\xi_r$.

Source: derived here.
-/
theorem tripleNativeClass_return :
    evenTripleHomologyIso.inv.hom tripleNativeClass = selectedNativeClass := by
  have h := congrArg (fun q => q.hom selectedNativeClass) evenTripleHomologyIso.hom_inv_id
  simpa only [tripleNativeClass, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using h

/-- **Actual three-model integer comparisons retain their finite composition homotopy.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and the tower $A_n=\mathbb Z$
with bond $2$. Put $r(n)=2n$, $s(n)=3n$ and $\beta:s^*A\to r^*A$ for its bonding coefficient.
Let $m_{r,s}=e_r^{-1};e_s$ use the actual cofinal equivalences,
$\eta=H^1(m_{r,s})$, $\xi_r\ne0$ the published even-model class and $\xi_s=\eta(\xi_r)$.

For the identity schedule $t(n)=n$, the actual integer model maps satisfy
$m_{r,s};m_{s,t}\simeq m_{r,t}$ by the finite return in the triple model.

Source: derived here.
-/
def integerModelCompositionHomotopy :
    Homotopy
      ((nativeRoosCofinalModelsEquiv tower evenIndex tripleIndex
          even_monotone triple_monotone even_cofinal triple_cofinal).hom ≫
        (nativeRoosCofinalModelsEquiv tower tripleIndex id
          triple_monotone monotone_id triple_cofinal (fun n => ⟨n, le_rfl⟩)).hom)
      (nativeRoosCofinalModelsEquiv tower evenIndex id
        even_monotone monotone_id even_cofinal (fun n => ⟨n, le_rfl⟩)).hom :=
  nativeRoosCofinalModelsCompositionHomotopy tower evenIndex tripleIndex id
    even_monotone triple_monotone monotone_id even_cofinal triple_cofinal
      (fun n => ⟨n, le_rfl⟩)

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasZeroObject D] [HasCountableProducts D] (F : ModuleCat.{0} ℤ ⥤ D) [F.Additive]

/-- **Every additive functor retains the actual integer even/triple model exchange.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and the tower $A_n=\mathbb Z$
with bond $2$. Put $r(n)=2n$, $s(n)=3n$ and $\beta:s^*A\to r^*A$ for its bonding coefficient.
Let $m_{r,s}=e_r^{-1};e_s$ use the actual cofinal equivalences,
$\eta=H^1(m_{r,s})$, $\xi_r\ne0$ the published even-model class and $\xi_s=\eta(\xi_r)$.

Fix preadditive $D$ with a zero object and countable products and additive $F:C\to D$.
With $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$, the actual square is
$F_*(m_{r,s});c_{F,s^*A}=c_{F,r^*A};m_{r,s}^{AF}$.

Source: derived here.
-/
theorem integerModelFunctor_exchange :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map evenTripleEquiv.hom ≫
        originalRoosFunctorComparison F (triple_monotone.functor.op ⋙ tower) =
      originalRoosFunctorComparison F (even_monotone.functor.op ⋙ tower) ≫
        (nativeRoosCofinalModelsEquiv (tower ⋙ F) evenIndex tripleIndex
          even_monotone triple_monotone even_cofinal triple_cofinal).hom :=
  nativeRoosCofinalModelsFunctor_exchange F tower evenIndex tripleIndex
    even_monotone triple_monotone even_cofinal triple_cofinal

/-- **The actual integer even/triple functor-comparison criterion is equivalent.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and the tower $A_n=\mathbb Z$
with bond $2$. Put $r(n)=2n$, $s(n)=3n$ and $\beta:s^*A\to r^*A$ for its bonding coefficient.
Let $m_{r,s}=e_r^{-1};e_s$ use the actual cofinal equivalences,
$\eta=H^1(m_{r,s})$, $\xi_r\ne0$ the published even-model class and $\xi_s=\eta(\xi_r)$.

Fix such an additive $F:C\to D$ and assume $D$ has native homology.
The actual comparisons $c_{F,r^*A}$ and $c_{F,s^*A}$ are quasi-isomorphisms simultaneously;
neither horizontal outcome is a premise.

Source: derived here.
-/
theorem integerModelFunctor_quasiIso_iff [CategoryWithHomology D] :
    HomologicalComplex.QuasiIso
        (originalRoosFunctorComparison F (even_monotone.functor.op ⋙ tower)) ↔
      HomologicalComplex.QuasiIso
        (originalRoosFunctorComparison F (triple_monotone.functor.op ⋙ tower)) :=
  (nativeRoosFunctorComparison_quasiIso_refinement_iff F tower evenIndex tripleIndex
    even_monotone triple_monotone even_cofinal triple_cofinal even_le_triple).symm

end NativeRoosIntegerModelExchangeControls
