/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveCoefficientQuotient
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Faithful vertex comparison of whole diagram coefficient quotients

The target of an additive coefficient functor may be an arbitrary diagram
category. Each native vertex evaluation induces a map of its coefficient
quotient to the vertex coefficient quotient. Together these maps are
faithful: vanishing at every vertex is exactly vanishing of the whole
generator diagram component.

The resulting dependent-product comparison is an actual injective linear
map. No finiteness of the vertex category or expected diagram comparison
isomorphism is required. Empty vertex categories give the earned zero case.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM uJ vJ uE vE

namespace MathlibExt.FiniteProjectiveCoefficientQuotient

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {J : Type uJ} [Category.{vJ} J]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  (F G : ModuleCat.{vM} R ⥤ J ⥤ E) [F.Additive] [G.Additive]

/-- **Native vertex evaluation gives a coefficient quotient map.**
At a vertex \(j\), the map sends the whole class \([\alpha]\) to the
class of its native vertex whiskering \([\alpha\star\operatorname{ev}_j]\).

**Context.** The original coefficient functors are additive into the
preadditive diagram category; zero of a whole generator component makes
its actual vertex component zero. The vertex universes are independent.

Source: derived here. -/
def vertexClass (j : J) : Class F G →ₗ[ℤ]
    Class (F ⋙ (evaluation J E).obj j) (G ⋙ (evaluation J E).obj j) :=
  (vanishingKernel F G).mapQ
    (vanishingKernel (F ⋙ (evaluation J E).obj j) (G ⋙ (evaluation J E).obj j))
    (((Functor.whiskeringRight (ModuleCat.{vM} R) (J ⥤ E) E).obj
      ((evaluation J E).obj j)).mapLinearMap ℤ) (by
        intro α hα
        change α.app (ModuleCat.of R (Shrink.{vM} R)) = 0 at hα
        change (α.app (ModuleCat.of R (Shrink.{vM} R))).app j = 0
        rw [hα]
        rfl)

/-- **Vertex class transport retains the original native whiskering.**
For \(\alpha:F\Rightarrow G\), its vertex image is
\([\operatorname{whiskerRight}(\alpha,\operatorname{ev}_j)]\).

Source: derived here. -/
@[simp] theorem vertexClass_classProjection (j : J) (α : F ⟶ G) :
    vertexClass F G j (classProjection F G α) =
      classProjection (F ⋙ (evaluation J E).obj j) (G ⋙ (evaluation J E).obj j)
        (whiskerRight α ((evaluation J E).obj j)) := rfl

/-- **All actual vertex classes detect the whole diagram coefficient class.**
A class \(q\in Q(F,G)\) is zero if and only if every actual
vertex class \(q_j\) is zero.

**Context.** The reverse implication uses native natural-transformation
extensionality on the whole small generator diagram component. No chosen
family of expected vertex comparisons is assumed.

Source: derived here. -/
theorem class_zero_iff_vertexClasses (q : Class F G) :
    q = 0 ↔ ∀ j : J, vertexClass F G j q = 0 := by
  obtain ⟨α, rfl⟩ := (vanishingKernel F G).mkQ_surjective q
  rw [classProjection_eq_zero_iff_generator]
  constructor
  · intro h j
    rw [vertexClass_classProjection, classProjection_eq_zero_iff_generator]
    change (α.app (ModuleCat.of R (Shrink.{vM} R))).app j = 0
    rw [h]
    rfl
  · intro h
    apply NatTrans.ext'
    funext j
    exact (classProjection_eq_zero_iff_generator
      (F ⋙ (evaluation J E).obj j) (G ⋙ (evaluation J E).obj j)
      (whiskerRight α ((evaluation J E).obj j))).mp (h j)

/-- **The actual vertex comparison is a linear map into the dependent product.**
The map sends \(q\) to \((q_j)_{j\in J}\) in the product of the
native vertex coefficient quotient modules.

**Context.** The vertex type can be infinite and each factor retains
its actual evaluated source and target coefficient functors.

Source: derived here. -/
def vertexComparison : Class F G →ₗ[ℤ]
    ((j : J) → Class (F ⋙ (evaluation J E).obj j) (G ⋙ (evaluation J E).obj j)) :=
  LinearMap.pi (vertexClass F G)

/-- **The product comparison keeps each original vertex class.**
For \(q\in Q(F,G)\), its component at \(j\) is \(q_j\).

Source: derived here. -/
@[simp] theorem vertexComparison_apply (q : Class F G) (j : J) :
    vertexComparison F G q j = vertexClass F G j q := rfl

/-- **The whole diagram-to-vertices comparison is faithful.**
The native linear map \(q\mapsto(q_j)_j\) is injective.

**Context.** Equality is tested by the actual difference class and
the earned whole-diagram zero criterion, without an isomorphism outcome premise.

Source: derived here. -/
theorem vertexComparison_injective : Function.Injective (vertexComparison F G) := by
  intro q q' h
  apply sub_eq_zero.mp
  apply (class_zero_iff_vertexClasses F G (q - q')).mpr
  intro j
  rw [map_sub, show vertexClass F G j q = vertexClass F G j q' from congrFun h j, sub_self]

/-- **A nonzero whole diagram class has an actual nonzero vertex witness.**
One has \(q\ne0\iff\exists j,\ q_j\ne0\).

**Context.** This is classical witness extraction from the proved
whole-diagram zero equivalence, retaining the original coefficient class.

Source: derived here. -/
theorem class_nonzero_iff_vertex (q : Class F G) :
    q ≠ 0 ↔ ∃ j : J, vertexClass F G j q ≠ 0 := by
  classical
  rw [class_zero_iff_vertexClasses]
  exact not_forall

/-- **An empty diagram category has only zero coefficient classes.**
If \(J\) is empty, every actual \(q\in Q(F,G)\) is zero.

**Context.** This is the native empty-vertex consequence of whole
diagram extensionality; no source-ring or carrier-universe restriction is added.

Source: derived here. -/
theorem class_zero_of_isEmpty [IsEmpty J] (q : Class F G) : q = 0 := by
  apply (class_zero_iff_vertexClasses F G q).mpr
  intro j
  exact isEmptyElim j

end MathlibExt.FiniteProjectiveCoefficientQuotient
