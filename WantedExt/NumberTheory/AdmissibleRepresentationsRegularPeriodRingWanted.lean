/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.RepresentationTheory.AdmissibleRepresentation.Exact
public import MathlibExt.RepresentationTheory.AdmissibleRepresentation.Tensor
public import MathlibExt.RepresentationTheory.AdmissibleRepresentation.Dual
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public noncomputable section

open CategoryTheory Representation
open scoped TensorProduct

universe u v

namespace MathlibExt.NumberTheory.AdmissibleRepresentationsRegularPeriodRingWanted

/-- Finite-dimensional representations with jointly continuous action, using the canonical
module topology. The coordinate-topology identification is included in
`continuousCategoryCompatibility`. -/
def finiteContinuousObjects (F : Type u) (G : Type v)
    [Field F] [TopologicalSpace F] [Group G] [TopologicalSpace G] :
    ObjectProperty (Rep.{u} F G) :=
  fun X => Module.Finite F X ∧
    letI := moduleTopology F X
    Continuous (fun p : G × X => X.ρ p.1 p.2)

/-- The admissible objects: the representations `X` that are finite-dimensional with jointly
continuous action for the canonical module topology (`finiteContinuousObjects`) and satisfy
`X.ρ.IsAdmissible act ⊤`, that is, the periods of `X` are finite-dimensional over `B^G` with
the same dimension as `X` over `F`. As a full subcategory, its morphisms are all linear
intertwiners. -/
def admissibleObjects (F : Type u) (G : Type v) (B : Type u)
    [Field F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    [CommRing B] [Algebra F B] (act : G →* (B →ₐ[F] B)) :
    ObjectProperty (Rep.{u} F G) :=
  fun X => finiteContinuousObjects F G X ∧ X.ρ.IsAdmissible act ⊤

/-- Fontaine's periods functor on underlying representations. Restricting it along the
inclusion of `admissibleObjects` gives the functor on continuous admissible objects. -/
def periodsFunctor (F : Type u) (G : Type v) (B : Type u)
    [Field F] [Group G] [CommRing B] [Algebra F B]
    (act : G →* (B →ₐ[F] B)) : Rep.{u} F G ⥤ ModuleCat (fixedSubalgebra B act ⊤) where
  obj X := ModuleCat.of _ (X.ρ.periods act ⊤)
  map f := ModuleCat.ofHom (periodsMap act ⊤ f.hom)
  map_id X := by
    apply ModuleCat.hom_ext
    exact periodsMap_id
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact periodsMap_comp g.hom f.hom

/-- Compatibility of the topology-forgetting presentation with the continuous category:
finite-basis coordinate topology, continuous morphisms, subspace and quotient topologies,
finite sums, tensors, and the continuous contragredient dual. The dual equivalence preserves
evaluation and the inverse-action formula, and uses the finite-dimensional induced topology
on both dual spaces. -/
def continuousCategoryCompatibility (F : Type u) (G : Type v)
    [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  (∀ (X : Rep.{u} F G) (n : ℕ) (b : Module.Basis (Fin n) F X),
    moduleTopology F X = TopologicalSpace.induced b.equivFun inferInstance) ∧
  (∀ (X Y : Rep.{u} F G), finiteContinuousObjects F G X →
    finiteContinuousObjects F G Y → ∀ f : X ⟶ Y,
    letI := moduleTopology F X
    letI := moduleTopology F Y
    Continuous f.hom) ∧
  (∀ (X : Rep.{u} F G), finiteContinuousObjects F G X →
    ∀ W : Subrepresentation X.ρ,
      finiteContinuousObjects F G (Rep.of W.toRepresentation) ∧
      finiteContinuousObjects F G (Rep.of W.quotient) ∧
      moduleTopology F W.toSubmodule =
        TopologicalSpace.induced W.toSubmodule.subtype (moduleTopology F X) ∧
      moduleTopology F (X ⧸ W.toSubmodule) =
        TopologicalSpace.coinduced W.toSubmodule.mkQ (moduleTopology F X)) ∧
  (∀ (X Y : Rep.{u} F G), finiteContinuousObjects F G X →
    finiteContinuousObjects F G Y →
      finiteContinuousObjects F G (Rep.of (X.ρ.prod Y.ρ)) ∧
      (letI := moduleTopology F X
       letI := moduleTopology F Y
       moduleTopology F (X × Y) = (inferInstance : TopologicalSpace (X × Y)))) ∧
  (∀ (X Y : Rep.{u} F G), finiteContinuousObjects F G X →
    finiteContinuousObjects F G Y →
      finiteContinuousObjects F G (Rep.of (X.ρ.tprod Y.ρ)) ∧
      (letI := moduleTopology F X
       letI := moduleTopology F Y
       letI := moduleTopology F (X ⊗[F] Y)
       Continuous (fun p : X × Y => p.1 ⊗ₜ[F] p.2))) ∧
  (∀ (X : Rep.{u} F G), finiteContinuousObjects F G X →
    finiteContinuousObjects F G (Rep.of X.ρ.dual) ∧
    (letI := moduleTopology F X
     letI := moduleTopology F (Module.Dual F X)
     letI := moduleTopology F (X →L[F] F)
     ∃ e : Module.Dual F X ≃ₗ[F] (X →L[F] F),
       (∀ φ, (e φ).toLinearMap = φ) ∧
       Continuous e ∧ Continuous e.symm ∧
       (∀ (g : G) (φ : Module.Dual F X) (x : X),
         e (X.ρ.dual g φ) x = e φ (X.ρ g⁻¹ x)) ∧
       Continuous (fun p : G × (X →L[F] F) => e (X.ρ.dual p.1 (e.symm p.2)))))

/-- The continuous dual periods comparison, transported along the evaluation-preserving
contragredient equivalence. Its defining equation identifies it with the existing
`periodsDual` after applying the periods functor to that equivalence. -/
def continuousDualComparison (F : Type u) (G : Type v) (B : Type u)
    [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [Group G] [TopologicalSpace G] [CommRing B] [Algebra F B]
    (act : G →* (B →ₐ[F] B)) (X : Rep.{u} F G) : Prop :=
  letI := moduleTopology F X
  letI := moduleTopology F (Module.Dual F X)
  letI := moduleTopology F (X →L[F] F)
  ∃ (ρc : Representation F G (X →L[F] F)) (e : X.ρ.dual.Equiv ρc),
    (∀ φ, (e φ).toLinearMap = φ) ∧ Continuous e ∧ Continuous e.symm ∧
    (∀ (g : G) (φ : X →L[F] F) (x : X), ρc g φ x = φ (X.ρ g⁻¹ x)) ∧
    admissibleObjects F G B act (Rep.of ρc) ∧
    Function.Bijective (periodsMap act ⊤ e.toIntertwiningMap) ∧
    ∃ κ : ρc.periods act ⊤ ≃ₗ[fixedSubalgebra B act ⊤]
        Module.Dual (fixedSubalgebra B act ⊤) (X.ρ.periods act ⊤),
      κ.toLinearMap.comp (periodsMap act ⊤ e.toIntertwiningMap) = X.ρ.periodsDual act ⊤

/-- **Admissible representations for a regular ring of periods.** Let `G` be a topological
group, `F` a topological field, and `B` a commutative topological `F`-algebra with jointly
continuous action `act`. Regularity comprises the domain hypothesis, invariants in the
fraction field already belonging to `B`, and invertibility of every nonzero element spanning
a stable `F`-line. Then `E = B^G` is a field. For every finite-dimensional continuous
representation the comparison map is injective, its periods are finite-dimensional over
`E`, and their dimension is at most the representation's dimension, with equality exactly
when the comparison map is an isomorphism, equivalently when it is admissible.

The representations carry the topology induced from finite-basis coordinates over `F`.
`continuousCategoryCompatibility` identifies this topology with `moduleTopology`, verifies
that every linear intertwiner is continuous, and checks subspaces, quotients, sums and
tensors. It identifies the algebraic dual with the continuous dual by evaluation, as a
homeomorphism for their finite-dimensional induced topologies, intertwining the
contragredient actions and asserting joint continuity of the continuous dual action.
Thus the full-subcategory presentation retains exactly the continuous morphisms and its
dual operation is the continuous dual.

Admissible continuous representations are closed under subobjects, quotients, finite direct
sums, tensors and continuous duals. Their periods functor is additive, exact and faithful;
its canonical tensor and dual comparison maps are isomorphisms.
`continuousDualComparison` supplies the continuous dual representation, its equivariant
homeomorphism from the algebraic dual, and an isomorphism `κ` satisfying
`κ ∘ D_B(e) = periodsDual`. This equation identifies the continuous evaluation comparison,
rather than merely the two dual spaces. Exactness is stated on
short exact sequences in this continuous category. Zero and binary sums express closure
under finite sums. The monoidal tensorator and unit map are the canonical periods maps.
No completeness or normed-field hypothesis is imposed.

Source: J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, draft dated
2022-05-26, §3.1, Definitions 3.9–3.13, Remark 3.10, and Theorem 3.14 (1)–(2).
The topology-compatibility clauses, the full-subcategory packaging and the monoidal
tensorator and unit data are this formulation's specification and are not credited to the
source. -/
public theorem_wanted admissibleRepresentations_of_regularPeriodRing
    (F : Type u) (G : Type v) (B : Type u)
    [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommRing B] [IsDomain B] [Algebra F B]
    [TopologicalSpace B] [IsTopologicalRing B] [ContinuousSMul F B]
    (act : G →* (B →ₐ[F] B))
    (hcontinuous : Continuous (fun p : G × B => act p.1 p.2))
    (hregular : IsRegularPeriodRing act ⊤) :
    continuousCategoryCompatibility F G ∧
    IsField (fixedSubalgebra B act ⊤) ∧
    (∀ X : Rep.{u} F G, finiteContinuousObjects F G X →
      Function.Injective (X.ρ.comparison act ⊤) ∧
      Module.Finite (fixedSubalgebra B act ⊤) (X.ρ.periods act ⊤) ∧
      Module.finrank (fixedSubalgebra B act ⊤) (X.ρ.periods act ⊤) ≤ Module.finrank F X ∧
      (Module.finrank (fixedSubalgebra B act ⊤) (X.ρ.periods act ⊤) = Module.finrank F X ↔
        Function.Bijective (X.ρ.comparison act ⊤)) ∧
      (X.ρ.IsAdmissible act ⊤ ↔ Function.Bijective (X.ρ.comparison act ⊤))) ∧
    (∀ (X Y : Rep.{u} F G), Nonempty (X ≅ Y) →
      (admissibleObjects F G B act X ↔ admissibleObjects F G B act Y)) ∧
    admissibleObjects F G B act (Rep.trivial F G F) ∧
    admissibleObjects F G B act (Rep.trivial F G (Fin 0 → F)) ∧
    (∀ (X : Rep.{u} F G), admissibleObjects F G B act X →
      ∀ W : Subrepresentation X.ρ,
        admissibleObjects F G B act (Rep.of W.toRepresentation) ∧
        admissibleObjects F G B act (Rep.of W.quotient)) ∧
    (∀ (X Y : Rep.{u} F G),
      admissibleObjects F G B act (Rep.of (X.ρ.prod Y.ρ)) ↔
        admissibleObjects F G B act X ∧ admissibleObjects F G B act Y) ∧
    (∀ (X Y : Rep.{u} F G), admissibleObjects F G B act X →
      admissibleObjects F G B act Y →
        admissibleObjects F G B act (Rep.of (X.ρ.tprod Y.ρ)) ∧
        Function.Bijective (periodsTensor X.ρ Y.ρ act ⊤)) ∧
    (∀ (X : Rep.{u} F G), admissibleObjects F G B act X →
      admissibleObjects F G B act (Rep.of X.ρ.dual) ∧
      Function.Bijective (X.ρ.periodsDual act ⊤) ∧
      continuousDualComparison F G B act X) ∧
    (∀ (X Y Z : (admissibleObjects F G B act).FullSubcategory)
      (f : X ⟶ Y) (g : Y ⟶ Z),
      Function.Injective f.hom.hom → Function.Exact f.hom.hom g.hom.hom →
      Function.Surjective g.hom.hom →
        Function.Injective (periodsMap act ⊤ f.hom.hom) ∧
        Function.Exact (periodsMap act ⊤ f.hom.hom) (periodsMap act ⊤ g.hom.hom) ∧
        Function.Surjective (periodsMap act ⊤ g.hom.hom)) ∧
    ((admissibleObjects F G B act).ι ⋙ periodsFunctor F G B act).Additive ∧
    ((admissibleObjects F G B act).ι ⋙ periodsFunctor F G B act).Faithful ∧
    (∃ hmonoidal : (admissibleObjects F G B act).IsMonoidal,
      letI := hmonoidal
      let D := (admissibleObjects F G B act).ι ⋙ periodsFunctor F G B act
      ∃ monoidal : D.Monoidal,
        letI := monoidal
        (∀ X Y : (admissibleObjects F G B act).FullSubcategory,
          (Functor.LaxMonoidal.μ D X Y).hom = periodsTensor X.obj.ρ Y.obj.ρ act ⊤) ∧
        (∀ e : fixedSubalgebra B act ⊤,
          ((Functor.LaxMonoidal.ε D).hom e).val = (e : B) ⊗ₜ[F] (1 : F)))

end MathlibExt.NumberTheory.AdmissibleRepresentationsRegularPeriodRingWanted
