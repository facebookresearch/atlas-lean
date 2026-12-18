/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.ShapeCoefficientObstructionKernel

/-!
# Restriction of compatible coefficients and loss of obstruction information

An actual edge-preserving vertex map restricts compatible coefficient families.
The corresponding additive map on mapped-complex transformations has the exact
decomposition matrix (a,k) ↦ (a restricted along f,0). This computes its kernel
without assuming that every transformation is determined by its coefficients.
-/

@[expose] public noncomputable section

open HomologicalComplex

namespace CategoryTheory.NatTrans

universe uC vC uD vD uι uκ uλ

variable {C : Type uC} {D : Type uD}
  [Category.{vC} C] [Category.{vD} D]
  [HasZeroMorphisms C] [Preadditive D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  {ι : Type uι} {κ : Type uκ} {λ : Type uλ}

/-- Actual additive restriction of compatible families along a vertex map.

Let C have zero morphisms, D be preadditive, and F,G : C ⥤ D preserve zero.
For shapes c on ι and c' on κ, write A_c,A_{c'} for their compatible-family
subgroups. An actual edge-preserving function f : ι → κ gives the typed map
ρ_f : A_{c'} →+ A_c, with (ρ_f a)_i = a_{f i}.

Hypotheses: the displayed structures and actual edge preservation hf.
Source: precomposition of the original compatible coefficient families.
-/
def shapeCoefficientRestrictionAddMonoidHom
    (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j)) :
    ↥(compatibleShapeCoefficientSubgroup (F := F) (G := G) c') →+
      ↥(compatibleShapeCoefficientSubgroup (F := F) (G := G) c) where
  toFun a := ⟨fun i => a.val (f i),
    fun i j hij => a.property (f i) (f j) (hf i j hij)⟩
  map_zero' := by
    apply Subtype.ext
    rfl
  map_add' a b := by
    apply Subtype.ext
    rfl

/-- Identity vertex restriction is the actual identity homomorphism on families.

For C,D,F,G and any shape c as above, restriction along id : ι → ι satisfies
ρ_id = AddMonoidHom.id A_c : A_c →+ A_c. This identity concerns compatible
families, without asserting that every mapped-complex transformation is fixed by π_c.

Hypotheses: arbitrary c, including self-loops and disconnected vertices.
Source: the explicit coefficient-family restriction formula.
-/
theorem shapeCoefficientRestriction_id (c : ComplexShape ι) :
    shapeCoefficientRestrictionAddMonoidHom (F := F) (G := G) c c
        (fun i => i) (fun _ _ h => h) =
      AddMonoidHom.id ↥(compatibleShapeCoefficientSubgroup (F := F) (G := G) c) := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  rfl

/-- Actual compatible-family restriction composes in the contravariant order.

For shapes c,c',c'' on ι,κ,λ and edge-preserving f : ι → κ, g : κ → λ,
the typed homomorphism identity is ρ_f.comp ρ_g = ρ_{g∘f} : A_{c''} →+ A_c.
The displayed composite proof transports each actual edge first by f, then by g.

Hypotheses: actual edge-preservation witnesses hf and hg only.
Source: ordinary precomposition of coefficient families.
-/
theorem shapeCoefficientRestriction_comp
    (c : ComplexShape ι) (c' : ComplexShape κ) (c'' : ComplexShape λ)
    (f : ι → κ) (g : κ → λ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (hg : ∀ i j, c'.Rel i j → c''.Rel (g i) (g j)) :
    (shapeCoefficientRestrictionAddMonoidHom (F := F) (G := G) c c' f hf).comp
        (shapeCoefficientRestrictionAddMonoidHom c' c'' g hg) =
      shapeCoefficientRestrictionAddMonoidHom c c'' (fun i => g (f i))
        (fun i j hij => hg (f i) (f j) (hf i j hij)) := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  rfl

/-- Surjective vertex restriction is injective on actual compatible families.

In the same c,c',f context, an actual surjective function f : ι → κ makes
ρ_f : A_{c'} → A_c injective. Equality of restrictions is reflected by choosing
a supplied preimage of each vertex of κ.

Hypotheses: the actual hf and hs, without a fullness or equivalence premise.
Source: pointwise equality of the original coefficient families.
-/
theorem shapeCoefficientRestriction_injective
    (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j)) (hs : Function.Surjective f) :
    Function.Injective
      (shapeCoefficientRestrictionAddMonoidHom (F := F) (G := G) c c' f hf) := by
  intro a b h
  apply Subtype.ext
  funext j
  rcases hs j with ⟨i, rfl⟩
  exact congrArg
    (fun a : ↥(compatibleShapeCoefficientSubgroup (F := F) (G := G) c) => a.val i) h

/-- The actual additive coefficient pullback on mapped-complex transformations.

For the preceding C,D,F,G,c,c',f,hf, put H_F^c = F.mapHomologicalComplex c.
The typed homomorphism P_f : (H_F^{c'} ⟶ H_G^{c'}) →+ (H_F^c ⟶ H_G^c)
is constructed as R_c.comp (ρ_f.comp E_{c'}), using actual extraction E and
the additive family map R. Its computation is the existing coefficient pullback.

Hypotheses: actual edge preservation, without coefficient-reconstruction input.
Source: canonical composition of the three constructed additive homomorphisms.
-/
def shapeCoefficientPullbackAddMonoidHom
    (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j)) :
    (F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') →+
      (F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) :=
  (compatibleShapeCoefficientAddMonoidHom c).comp
    ((shapeCoefficientRestrictionAddMonoidHom c c' f hf).comp
      (shapeCoefficientExtractionAddMonoidHom c'))

/-- The additive pullback homomorphism computes the original coefficient map.

For θ : H_F^{c'} ⟶ H_G^{c'}, the exact typed formula in the preceding context is
P_f(θ) = pullbackShapeCoefficient c c' f hf θ : H_F^c ⟶ H_G^c.

Hypotheses: the actual shape map hf and the weak additive context above.
Source: the original family formula and canonical additive-homomorphism composition.
-/
@[simp]
theorem shapeCoefficientPullbackAddMonoidHom_apply
    (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (θ : F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') :
    shapeCoefficientPullbackAddMonoidHom c c' f hf θ =
      pullbackShapeCoefficient c c' f hf θ :=
  rfl

/-- The actual pullback matrix in coefficient-and-obstruction coordinates.

Write D_c : (H_F^c ⟶ H_G^c) ≃+ A_c × K_c for the earned additive decomposition.
For each actual θ : H_F^{c'} ⟶ H_G^{c'}, the typed identity is
D_c(P_f θ) = (ρ_f((D_{c'} θ).1),0) : A_c × K_c. Thus the entire obstruction
component of θ is killed, while its actual family is restricted along f.

Hypotheses: arbitrary c,c', actual hf; no assumed vanishing of the obstruction.
Source: E_c R_c = id and the explicit remainder in the constructed decomposition.
-/
theorem shapeCoefficientPullback_decomposition
    (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (θ : F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') :
    shapeCoefficientObstructionDecomposition c
        (shapeCoefficientPullbackAddMonoidHom c c' f hf θ) =
      (shapeCoefficientRestrictionAddMonoidHom c c' f hf
        (shapeCoefficientObstructionDecomposition c' θ).1, 0) := by
  let a := shapeCoefficientRestrictionAddMonoidHom c c' f hf
    (shapeCoefficientExtractionAddMonoidHom c' θ)
  apply Prod.ext
  · change shapeCoefficientExtractionAddMonoidHom c
      (compatibleShapeCoefficientAddMonoidHom c a) = a
    exact shapeCoefficientExtraction_family c a
  · apply Subtype.ext
    change compatibleShapeCoefficientAddMonoidHom c a -
      compatibleShapeCoefficientAddMonoidHom c
        (shapeCoefficientExtractionAddMonoidHom c
          (compatibleShapeCoefficientAddMonoidHom c a)) = 0
    rw [shapeCoefficientExtraction_family, sub_self]

/-- The explicit coordinate map sends every actual pair (a,k) to (ρ_f(a),0).

For a : A_{c'} and k : K_{c'}, the exact result in the same shape-map context is
D_c(P_f(D_{c'}⁻¹(a,k))) = (ρ_f(a),0) : A_c × K_c. The inverse computes
R_{c'}(a) + k.val, and the kernel element has zero extracted coefficients.

Hypotheses: actual compatible a and intrinsic k, without an expected pair isomorphism.
Source: the original inverse computation and the earned decomposition matrix.
-/
theorem shapeCoefficientPullback_decomposition_pair
    (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (a : ↥(compatibleShapeCoefficientSubgroup (F := F) (G := G) c'))
    (k : ↥(shapeCoefficientObstructionSubgroup (F := F) (G := G) c')) :
    shapeCoefficientObstructionDecomposition c
        (shapeCoefficientPullbackAddMonoidHom c c' f hf
          ((shapeCoefficientObstructionDecomposition c').symm (a, k))) =
      (shapeCoefficientRestrictionAddMonoidHom c c' f hf a, 0) := by
  have hk : shapeCoefficientExtractionAddMonoidHom c' k.val = 0 := k.property
  have hE : shapeCoefficientExtractionAddMonoidHom c'
      ((shapeCoefficientObstructionDecomposition c').symm (a, k)) = a := by
    rw [shapeCoefficientObstructionDecomposition_symm_apply, map_add,
      shapeCoefficientExtraction_family, hk, add_zero]
  rw [shapeCoefficientPullback_decomposition]
  change (shapeCoefficientRestrictionAddMonoidHom c c' f hf
    (shapeCoefficientExtractionAddMonoidHom c'
      ((shapeCoefficientObstructionDecomposition c').symm (a, k))), 0) =
    (shapeCoefficientRestrictionAddMonoidHom c c' f hf a, 0)
  rw [hE]

/-- The zero locus of actual pullback is exactly the zero restricted family.

For θ : H_F^{c'} ⟶ H_G^{c'} in the same context, the typed criterion is
P_f(θ) = 0 ↔ ρ_f(E_{c'} θ) = 0 : A_c. It follows from the earned injectivity
of R_c via its actual left inverse E_c.

Hypotheses: arbitrary shapes and actual edge preservation, with no surjectivity.
Source: the constructed pullback and E_c R_c = id.
-/
theorem shapeCoefficientPullback_zero_iff
    (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (θ : F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') :
    shapeCoefficientPullbackAddMonoidHom c c' f hf θ = 0 ↔
      shapeCoefficientRestrictionAddMonoidHom c c' f hf
        (shapeCoefficientExtractionAddMonoidHom c' θ) = 0 := by
  let a := shapeCoefficientRestrictionAddMonoidHom c c' f hf
    (shapeCoefficientExtractionAddMonoidHom c' θ)
  change compatibleShapeCoefficientAddMonoidHom c a = 0 ↔ a = 0
  constructor
  · intro h
    have hE := congrArg (shapeCoefficientExtractionAddMonoidHom c) h
    rw [shapeCoefficientExtraction_family, map_zero] at hE
    exact hE
  · intro h
    rw [h, map_zero]

/-- Surjective vertex change has precisely the intrinsic obstruction kernel.

For actual surjective, edge-preserving f : ι → κ and θ : H_F^{c'} ⟶ H_G^{c'},
the typed criterion is P_f(θ) = 0 ↔ θ ∈ K_{c'}. Every intrinsic obstruction is
killed; surjectivity ensures that no nonzero compatible family is also lost.

Hypotheses: the displayed hf and hs, without a fullness or desired equivalence premise.
Source: the exact zero criterion and earned injectivity of compatible-family restriction.
-/
theorem shapeCoefficientPullback_zero_iff_of_surjective
    (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j)) (hs : Function.Surjective f)
    (θ : F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') :
    shapeCoefficientPullbackAddMonoidHom c c' f hf θ = 0 ↔
      θ ∈ shapeCoefficientObstructionSubgroup c' := by
  rw [shapeCoefficientPullback_zero_iff]
  change shapeCoefficientRestrictionAddMonoidHom c c' f hf
    (shapeCoefficientExtractionAddMonoidHom c' θ) = 0 ↔
    shapeCoefficientExtractionAddMonoidHom c' θ = 0
  constructor
  · intro h
    apply shapeCoefficientRestriction_injective c c' f hf hs
    rw [map_zero]
    exact h
  · intro h
    rw [h, map_zero]

end CategoryTheory.NatTrans
