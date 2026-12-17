/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientFiniteConeProperties

/-!
# Detecting coefficient properties on finite projective modules

Let \(R\) be an arbitrary ring, \(E\) a preadditive category, and
\(\alpha:F\Rightarrow G\) a natural transformation between additive functors
from \(R\)-modules to \(E\). A morphism property stable under finite products
and arrow retracts holds on every finite projective module if and only if it
holds on the rank-one free module \(R\). The coproduct version uses the dual
finite stability hypothesis. Abelian target categories are included.

Finite generation supplies a finite linear-combination surjection, and
projectivity supplies its section. The resulting retract maps are actual
module homomorphisms. The coefficient comparison uses the original naturality
square and the native limiting or colimiting cones; no exactness or linearity
of the coefficient functors over \(R\) is required.

The ring, module-carrier universe and target-category universes are independent.
When the ring is small in the carrier universe, the rank-one free module is
represented there by a linearly equivalent small model of \(R\). Rank zero
is retained and does not supply an artificial coefficient failure witness.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM uE vE

namespace ModuleCat

variable {R : Type uR} [Ring R] [Small.{vM} R]

private theorem finiteProjectiveRetractPi (M : ModuleCat.{vM} R)
    [Module.Finite R M] [Module.Projective R M] :
    ∃ n : ℕ, Nonempty (Retract M (ModuleCat.of R (Fin n → Shrink.{vM} R))) := by
  obtain ⟨n, gens, hgens⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let p : (Fin n → R) →ₗ[R] M := Fintype.linearCombination R gens
  have hp : Function.Surjective p := by
    apply LinearMap.range_eq_top.1
    change LinearMap.range (Fintype.linearCombination R gens) = ⊤
    rw [Fintype.range_linearCombination R gens, hgens]
  let e : (Fin n → Shrink.{vM} R) ≃ₗ[R] (Fin n → R) :=
    LinearEquiv.piCongrRight (fun _ : Fin n => Shrink.linearEquiv.{vM} R R)
  let q : (Fin n → Shrink.{vM} R) →ₗ[R] M := p.comp e.toLinearMap
  have hq : Function.Surjective q := hp.comp e.surjective
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q (LinearMap.id : M →ₗ[R] M) hq
  refine ⟨n, ⟨{ i := ModuleCat.ofHom s, r := ModuleCat.ofHom q, retract := ?_ }⟩⟩
  apply ModuleCat.hom_ext
  change q.comp s = LinearMap.id
  exact hs

end ModuleCat

namespace CategoryTheory.NatTrans

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]

private theorem smallRegular_finite_projective :
    Module.Finite R (Shrink.{vM} R) ∧ Module.Projective R (Shrink.{vM} R) := by
  exact ⟨Module.Finite.equiv (Shrink.linearEquiv.{vM} R R).symm,
    Module.Projective.of_equiv' (Shrink.linearEquiv.{vM} R R).symm⟩

/-- **Coefficient properties on finite projective modules.** If \(P\) holds
for the rank-one free component \(\alpha_R\), it holds for \(\alpha_M\) on
every finite projective \(R\)-module \(M\), using its actual retract of a finite
free module and the original coefficient square.

**Hypotheses.** \(R\) is a ring, \(E\) is preadditive, and \(F,G\) are additive
functors from \(R\)-modules to \(E\). The property \(P\) is stable under finite
products and arrow retracts. The ring is small in the chosen carrier universe;
\(R\) is represented by its small linearly equivalent model. The module \(M\)
is finitely generated and projective, with rank zero allowed.

Source: derived here. -/
theorem property_app_of_finite_projective (P : MorphismProperty E)
    [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (α : F ⟶ G)
    (M : ModuleCat.{vM} R) [Module.Finite R M] [Module.Projective R M]
    (hR : P (α.app (ModuleCat.of R (Shrink.{vM} R)))) : P (α.app M) := by
  obtain ⟨n, ⟨hM⟩⟩ := ModuleCat.finiteProjectiveRetractPi (R := R) M
  let Gen : ModuleCat.{vM} R := ModuleCat.of R (Shrink.{vM} R)
  let N : ModuleCat.{vM} R := ModuleCat.of R (Fin n → Shrink.{vM} R)
  have hN : P (α.app N) := by
    letI : P.IsStableUnderLimitsOfShape (Discrete (Fin n)) := by infer_instance
    exact property_app_of_isLimit P α (Discrete.functor (fun _ : Fin n => Gen))
      (ModuleCat.productCone (fun _ : Fin n => Gen))
      (ModuleCat.productConeIsLimit (fun _ : Fin n => Gen)) (fun _ => hR)
  exact P.of_retract (α.retractArrowApp hM) hN

/-- **The coproduct coefficient criterion.** Property \(P\) of \(\alpha_R\)
extends to every finite projective \(M\) when \(P\) is stable under finite
coproducts and arrow retracts. The finite coproduct is identified with the
actual finite-free source by its canonical module isomorphism.

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, \(F,G\) are additive, and \(M\) is finitely generated and projective.
No commutativity of \(R\) or exactness of the coefficient functors is assumed.
The empty finite coproduct is included.

Source: derived here. -/
theorem property_app_of_finite_projective_coproduct (P : MorphismProperty E)
    [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (α : F ⟶ G)
    (M : ModuleCat.{vM} R) [Module.Finite R M] [Module.Projective R M]
    (hR : P (α.app (ModuleCat.of R (Shrink.{vM} R)))) : P (α.app M) := by
  obtain ⟨n, ⟨hM⟩⟩ := ModuleCat.finiteProjectiveRetractPi (R := R) M
  let Gen : ModuleCat.{vM} R := ModuleCat.of R (Shrink.{vM} R)
  let B : Fin n → ModuleCat.{vM} R := fun _ => Gen
  let N : ModuleCat.{vM} R := ModuleCat.of R (Fin n → Shrink.{vM} R)
  let e : biproduct B ≅ N := ModuleCat.biproductIsoPi B
  have hB : P (α.app (biproduct B)) := by
    letI : P.IsStableUnderColimitsOfShape (Discrete (Fin n)) := by infer_instance
    exact property_app_of_isColimit P α (Discrete.functor B)
      (biproduct.bicone B).toCocone (biproduct.isColimit B) (fun _ => hR)
  have hN : P (α.app N) :=
    (P.arrow_mk_iso_iff (Arrow.isoMk (F.mapIso e) (G.mapIso e)
      (by exact α.naturality e.hom))).mp hB
  exact P.of_retract (α.retractArrowApp hM) hN

/-- **Detection on the rank-one generator.** All finite projective components
of \(\alpha\) have \(P\) exactly when its rank-one free component has \(P\).
The reverse implication uses the finite generation and projectivity of the
rank-one generator itself.

**Hypotheses.** \(R\) is a ring small in the carrier universe; \(E\) is
preadditive; \(F,G\) are additive; and \(P\) is stable under finite products and
arrow retracts. The quantifier includes the zero module.

Source: derived here. -/
theorem property_app_on_finite_projectives_iff (P : MorphismProperty E)
    [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (α : F ⟶ G) :
    (∀ M : ModuleCat.{vM} R, Module.Finite R M → Module.Projective R M → P (α.app M)) ↔
      P (α.app (ModuleCat.of R (Shrink.{vM} R))) := by
  constructor
  · intro h
    exact h _ (smallRegular_finite_projective (R := R)).1
      (smallRegular_finite_projective (R := R)).2
  · intro h M hfin hproj
    letI : Module.Finite R M := hfin
    letI : Module.Projective R M := hproj
    exact property_app_of_finite_projective P F G α M h

/-- **Coproduct detection on the generator.** Property \(P\) holds on every
finite projective component precisely when it holds on \(\alpha_R\). This
criterion keeps the finite-coproduct stability needed for epimorphisms.

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, \(F,G\) are additive, and \(P\) is stable under finite coproducts
and arrow retracts. All finite projective modules are quantified.

Source: derived here. -/
theorem property_app_on_finite_projectives_iff_coproduct (P : MorphismProperty E)
    [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (α : F ⟶ G) :
    (∀ M : ModuleCat.{vM} R, Module.Finite R M → Module.Projective R M → P (α.app M)) ↔
      P (α.app (ModuleCat.of R (Shrink.{vM} R))) := by
  constructor
  · intro h
    exact h _ (smallRegular_finite_projective (R := R)).1
      (smallRegular_finite_projective (R := R)).2
  · intro h M hfin hproj
    letI : Module.Finite R M := hfin
    letI : Module.Projective R M := hproj
    exact property_app_of_finite_projective_coproduct P F G α M h

/-- **Actual failures are detected on the generator.** Some finite projective
component fails \(P\) if and only if \(\alpha_R\) fails \(P\). The rank-one free
module provides the converse witness; a zero module is never inserted as an
artificial boundary witness.

**Hypotheses.** \(R\) is a ring small in the carrier universe; \(E\) is
preadditive; \(F,G\) are additive; and \(P\) is stable under finite products
and arrow retracts.

Source: derived here. -/
theorem exists_finite_projective_failure_iff (P : MorphismProperty E)
    [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (α : F ⟶ G) :
    (∃ M : ModuleCat.{vM} R, Module.Finite R M ∧ Module.Projective R M ∧ ¬ P (α.app M)) ↔
      ¬ P (α.app (ModuleCat.of R (Shrink.{vM} R))) := by
  constructor
  · rintro ⟨M, hfin, hproj, hbad⟩ hR
    letI : Module.Finite R M := hfin
    letI : Module.Projective R M := hproj
    exact hbad (property_app_of_finite_projective P F G α M hR)
  · intro hR
    exact ⟨_, (smallRegular_finite_projective (R := R)).1,
      (smallRegular_finite_projective (R := R)).2, hR⟩

/-- **Coproduct failures are detected on the generator.** A finite projective
component fails \(P\) precisely when the rank-one free component fails it.
This retains an actual failure object, including for epimorphism properties.

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, \(F,G\) are additive, and \(P\) is stable under finite coproducts
and arrow retracts.

Source: derived here. -/
theorem exists_finite_projective_failure_iff_coproduct (P : MorphismProperty E)
    [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (α : F ⟶ G) :
    (∃ M : ModuleCat.{vM} R, Module.Finite R M ∧ Module.Projective R M ∧ ¬ P (α.app M)) ↔
      ¬ P (α.app (ModuleCat.of R (Shrink.{vM} R))) := by
  constructor
  · rintro ⟨M, hfin, hproj, hbad⟩ hR
    letI : Module.Finite R M := hfin
    letI : Module.Projective R M := hproj
    exact hbad (property_app_of_finite_projective_coproduct P F G α M hR)
  · intro hR
    exact ⟨_, (smallRegular_finite_projective (R := R)).1,
      (smallRegular_finite_projective (R := R)).2, hR⟩

private theorem monomorphisms_finiteProducts :
    (MorphismProperty.monomorphisms E).IsStableUnderFiniteProducts := by
  constructor
  intro J _
  exact MorphismProperty.IsStableUnderProductsOfShape.mk
    (MorphismProperty.monomorphisms E) J (by
      intro X Y _ _ f hf
      letI : ∀ j, Mono (f j) := hf
      change Mono (Limits.Pi.map f)
      infer_instance)

private theorem epimorphisms_finiteCoproducts :
    (MorphismProperty.epimorphisms E).IsStableUnderFiniteCoproducts := by
  constructor
  intro J _
  exact MorphismProperty.IsStableUnderCoproductsOfShape.mk
    (MorphismProperty.epimorphisms E) J (by
      intro X Y _ _ f hf
      letI : ∀ j, Epi (f j) := hf
      change Epi (Limits.Sigma.map f)
      infer_instance)

private theorem isomorphisms_finiteCoproducts :
    (MorphismProperty.isomorphisms E).IsStableUnderFiniteCoproducts := by
  constructor
  intro J _
  infer_instance

/-- **Monomorphisms on finite projective modules.** If the rank-one free
component of \(\alpha\) is a monomorphism, every finite projective component
is a monomorphism. The proof uses finite products and actual arrow retracts.

**Hypotheses.** \(R\) is a ring small in the carrier universe; \(E\) is
preadditive; \(F,G\) are additive; and \(M\) is finitely generated and projective.

Source: derived here. -/
theorem mono_app_of_finite_projective
    (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (α : F ⟶ G)
    (M : ModuleCat.{vM} R) [Module.Finite R M] [Module.Projective R M]
    [Mono (α.app (ModuleCat.of R (Shrink.{vM} R)))] : Mono (α.app M) := by
  letI : (MorphismProperty.monomorphisms E).IsStableUnderFiniteProducts :=
    monomorphisms_finiteProducts
  exact property_app_of_finite_projective (MorphismProperty.monomorphisms E)
    F G α M inferInstance

/-- **Epimorphisms on finite projective modules.** A rank-one free epimorphism
component makes every finite projective component an epimorphism. This uses
finite coproducts, preserving the distinction from the monomorphism criterion.

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, \(F,G\) are additive, and \(M\) is finitely generated and projective.

Source: derived here. -/
theorem epi_app_of_finite_projective
    (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (α : F ⟶ G)
    (M : ModuleCat.{vM} R) [Module.Finite R M] [Module.Projective R M]
    [Epi (α.app (ModuleCat.of R (Shrink.{vM} R)))] : Epi (α.app M) := by
  letI : (MorphismProperty.epimorphisms E).IsStableUnderFiniteCoproducts :=
    epimorphisms_finiteCoproducts
  exact property_app_of_finite_projective_coproduct (MorphismProperty.epimorphisms E)
    F G α M inferInstance

/-- **Isomorphisms on finite projective modules.** An isomorphism on the
rank-one free coefficient component gives an isomorphism on every finite
projective module. Its forward map remains the original component of \(\alpha\).

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, \(F,G\) are additive, and \(M\) is finitely generated and projective.

Source: derived here. -/
theorem isIso_app_of_finite_projective
    (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (α : F ⟶ G)
    (M : ModuleCat.{vM} R) [Module.Finite R M] [Module.Projective R M]
    [IsIso (α.app (ModuleCat.of R (Shrink.{vM} R)))] : IsIso (α.app M) := by
  letI : (MorphismProperty.isomorphisms E).IsStableUnderFiniteCoproducts :=
    isomorphisms_finiteCoproducts
  exact property_app_of_finite_projective_coproduct (MorphismProperty.isomorphisms E)
    F G α M inferInstance

end CategoryTheory.NatTrans
