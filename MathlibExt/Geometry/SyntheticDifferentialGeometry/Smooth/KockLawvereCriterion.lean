/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Smooth.DualPoints
public import MathlibExt.RingTheory.DualNumber.CoordinateClassification

/-!
# Smooth coordinate criteria and their real producers

For a commutative real algebra `A`, Cartesian functional calculus means that
`Functions Y →ₐ[ℝ] A` is bijective with arbitrary coordinate tuples, for every
finite Cartesian space `Y`. `HasBijectiveDerivationCoordinates A` is the
analogous coordinate bijectivity for derivations along each such algebra map,
with values in the coefficient algebra `A` itself.

This self-valued property does not classify derivations into arbitrary `A`-modules
and does not assert ordinary algebraic cotangent freeness. Both predicates are
properties of literal coordinate maps, not fields carrying desired instances.

The real field and each smooth-function algebra have both properties. In a
real algebra with functional calculus, every tangent-coordinate tuple is
realized by a derivation. Adjoining dual numbers preserves both properties,
and both properties transfer along real-algebra equivalences. The resulting
equivalences classify algebra maps at these stages;
no representability of a disk, full Kock–Lawvere topos or arbitrary finite-Weil
functional calculus is asserted.
-/

@[expose] public section
noncomputable section
open scoped ContDiff Manifold
open CategoryTheory

namespace SyntheticDifferentialGeometry.Smooth.CartesianSpace

universe uA uB

/-- A commutative real algebra `A` has Cartesian smooth functional calculus when,
for every finite Cartesian space `Y`, the map
`φ ↦ (i ↦ φ (coordinate Y i))` from `Functions Y →ₐ[ℝ] A` to
`Fin Y.dimension → A` is bijective. -/
def HasFunctionalCalculus (A : Type uA) [CommRing A] [Algebra ℝ A] : Prop :=
  ∀ Y : CartesianSpace, Function.Bijective (AlgHom.coordinates ℝ A (coordinate Y))

/-- For a commutative real algebra `A`, the property that for every `Y` and
`φ : Functions Y →ₐ[ℝ] A`, the map `d ↦ (i ↦ d (coordinate Y i))` from
`A`-valued derivations along `φ` to `Fin Y.dimension → A` is bijective. -/
def HasBijectiveDerivationCoordinates (A : Type uA) [CommRing A] [Algebra ℝ A] : Prop :=
  ∀ (Y : CartesianSpace) (φ : Functions Y →ₐ[ℝ] A),
    Function.Bijective (Derivation.Along.coordinates (coordinate Y) φ)

/-- Cartesian functional calculus transfers along a real-algebra equivalence
`e : A ≃ₐ[ℝ] C`; the carriers may lie in different universes. -/
lemma HasFunctionalCalculus.of_algEquiv {A : Type uA} {C : Type uB} [CommRing A] [Algebra ℝ A]
    [CommRing C] [Algebra ℝ C] (e : A ≃ₐ[ℝ] C) (h : HasFunctionalCalculus A) :
    HasFunctionalCalculus C :=
  fun Y ↦ AlgHom.coordinates_bijective_of_algEquiv _ e (h Y)

/-- Self-valued derivation-coordinate bijectivity transfers along a real-algebra
equivalence `e : A ≃ₐ[ℝ] C`; the carriers may lie in different universes. -/
lemma HasBijectiveDerivationCoordinates.of_algEquiv {A : Type uA} {C : Type uB}
    [CommRing A] [Algebra ℝ A]
    [CommRing C] [Algebra ℝ C] (e : A ≃ₐ[ℝ] C) (h : HasBijectiveDerivationCoordinates A) :
    HasBijectiveDerivationCoordinates C :=
  fun Y φ ↦ Derivation.Along.coordinates_bijective_of_algEquiv _ e φ (h Y _)

/-- Each `Functions X` has Cartesian functional calculus; a tuple `c` is realized
by precomposition with `mapOfCoordinates X Y c`. -/
lemma functions_hasFunctionalCalculus (X : CartesianSpace) :
    HasFunctionalCalculus (Functions X) := by
  intro Y
  constructor
  · intro φ ψ h
    have hm : mapOfAlgHom φ = mapOfAlgHom ψ := by
      apply ContMDiffMap.ext
      intro x
      ext i
      exact DFunLike.congr_fun (congrFun h i) x
    rw [← precomp_mapOfAlgHom φ, ← precomp_mapOfAlgHom ψ, hm]
  · intro c
    refine ⟨ContMDiffMap.compRightAlgHom ℝ ℝ (mapOfCoordinates X Y c), ?_⟩
    funext i
    apply ContMDiffMap.ext
    intro x
    rfl

/-- The real field has Cartesian functional calculus: an arbitrary real
coordinate tuple is realized by evaluation at its Euclidean point. -/
lemma real_hasFunctionalCalculus : HasFunctionalCalculus ℝ := by
  intro Y
  constructor
  · intro φ ψ h
    have hp : pointOfCharacter φ = pointOfCharacter ψ := by
      ext i
      exact congrFun h i
    ext f
    rw [character_eq_evaluation φ f, character_eq_evaluation ψ f, hp]
  · intro c
    exact ⟨evaluation (WithLp.toLp 2 c), rfl⟩

/-- Each `Functions X` has bijective self-valued derivation coordinates. Along `φ`,
a tuple `c` is realized by the tangent coefficient of
`familyJetEval (mapOfAlgHom φ) (mapOfCoordinates X Y c)`. -/
lemma functions_hasBijectiveDerivationCoordinates (X : CartesianSpace) :
    HasBijectiveDerivationCoordinates (Functions X) := by
  intro Y φ
  constructor
  · intro d e h
    have hF : DualNumber.liftDerivation φ d = DualNumber.liftDerivation φ e := by
      rw [family_eq_jetEval (DualNumber.liftDerivation φ d),
        family_eq_jetEval (DualNumber.liftDerivation φ e)]
      congr 1
      apply ContMDiffMap.ext
      intro x
      ext i
      exact DFunLike.congr_fun (congrFun h i) x
    apply Derivation.Along.ext
    intro f
    exact congrArg (fun F ↦ (F f).snd) hF
  · intro c
    let a := mapOfAlgHom φ
    let v := mapOfCoordinates X Y c
    let F := familyJetEval a v
    have hb : φ = DualNumber.baseAlgHom F := by
      apply AlgHom.ext
      intro f
      exact DFunLike.congr_fun (precomp_mapOfAlgHom φ).symm f
    refine ⟨Derivation.Along.rebase hb (DualNumber.tangentDerivation F), ?_⟩
    funext i
    apply ContMDiffMap.ext
    intro x
    rw [Derivation.Along.coordinates_apply, Derivation.Along.rebase_apply]
    exact fderiv_coordinate (a x) (v x) i

/-- The real field has bijective self-valued derivation coordinates. Along `φ`,
a tuple `c` is realized by `pointDerivative (pointOfCharacter φ) (WithLp.toLp 2 c)`. -/
lemma real_hasBijectiveDerivationCoordinates : HasBijectiveDerivationCoordinates ℝ := by
  intro Y φ
  constructor
  · intro d e h
    have hF : DualNumber.liftDerivation φ d = DualNumber.liftDerivation φ e := by
      rw [eq_jetEval (DualNumber.liftDerivation φ d),
        eq_jetEval (DualNumber.liftDerivation φ e)]
      congr 1
      ext i
      exact congrFun h i
    apply Derivation.Along.ext
    intro f
    exact congrArg (fun F ↦ (F f).snd) hF
  · intro c
    have hb : φ = evaluation (pointOfCharacter φ) := by
      ext f
      exact character_eq_evaluation φ f
    refine ⟨Derivation.Along.rebase hb
      (pointDerivative (pointOfCharacter φ) (WithLp.toLp 2 c)), ?_⟩
    funext i
    rw [Derivation.Along.coordinates_apply, Derivation.Along.rebase_apply,
      pointDerivative_apply, fderiv_coordinate]

variable {A : Type uA} [CommRing A] [Algebra ℝ A]

/-- If `A` has Cartesian functional calculus, every tuple `c` is the coordinate
tuple of a derivation along `φ : Functions Y →ₐ[ℝ] A`: the tangent coefficient of
`familyJetEval (prodFst Y Y) (prodSnd Y Y)` followed by the map
`Functions (product Y Y) →ₐ[ℝ] A` with coordinates `(φ (coordinate Y ·), c)`. -/
lemma derivationCoordinates_surjective_of_functionalCalculus
    (hfun : HasFunctionalCalculus A) (Y : CartesianSpace) (φ : Functions Y →ₐ[ℝ] A) :
    Function.Surjective (Derivation.Along.coordinates (coordinate Y) φ) := by
  intro c
  obtain ⟨ρ, hρ⟩ := (hfun (product Y Y)).2
    (Fin.addCases (AlgHom.coordinates ℝ A (coordinate Y) φ) c)
  have hρl (i : Fin Y.dimension) :
      ρ (coordinate (product Y Y) (Fin.castAdd Y.dimension i)) = φ (coordinate Y i) := by
    have hi := congrFun hρ (Fin.castAdd Y.dimension i)
    rw [Fin.addCases_left] at hi
    exact hi
  have hρr (i : Fin Y.dimension) :
      ρ (coordinate (product Y Y) (Fin.natAdd Y.dimension i)) = c i := by
    have hi := congrFun hρ (Fin.natAdd Y.dimension i)
    rw [Fin.addCases_right] at hi
    exact hi
  let a := prodFst Y Y
  let v := prodSnd Y Y
  let F := (DualNumber.mapAlgHom ρ).comp (familyJetEval a v)
  have ha (i : Fin Y.dimension) :
      (coordinate Y i).comp a = coordinate (product Y Y) (Fin.castAdd Y.dimension i) := by
    apply ContMDiffMap.ext
    intro x
    rfl
  have hv (i : Fin Y.dimension) :
      familyDirectionalDerivative (coordinate Y i) a v =
        coordinate (product Y Y) (Fin.natAdd Y.dimension i) := by
    apply ContMDiffMap.ext
    intro x
    exact fderiv_coordinate (a x) (v x) i
  have hb : φ = DualNumber.baseAlgHom F := by
    apply (hfun Y).1
    funext i
    change φ (coordinate Y i) = (DualNumber.mapAlgHom ρ
      (familyJetEval a v (coordinate Y i))).fst
    rw [DualNumber.fst_mapAlgHom]
    change φ (coordinate Y i) = ρ ((coordinate Y i).comp a)
    rw [ha, hρl]
  refine ⟨Derivation.Along.rebase hb (DualNumber.tangentDerivation F), ?_⟩
  funext i
  rw [Derivation.Along.coordinates_apply, Derivation.Along.rebase_apply]
  change (DualNumber.mapAlgHom ρ (familyJetEval a v (coordinate Y i))).snd = c i
  rw [DualNumber.snd_mapAlgHom]
  change ρ (familyDirectionalDerivative (coordinate Y i) a v) = c i
  rw [hv, hρr]

/-- If `A` has both Cartesian coordinate bijections, `A[ε]` has functional
calculus by the generic dual coordinate criterion. -/
lemma dualNumber_hasFunctionalCalculus (hfun : HasFunctionalCalculus A)
    (hder : HasBijectiveDerivationCoordinates A) : HasFunctionalCalculus (DualNumber A) :=
  fun Y ↦ DualNumber.bijective_coordinates (hfun Y) (hder Y)

/-- If `A` has both Cartesian coordinate bijections, `A[ε]` has bijective
self-valued derivation coordinates. -/
lemma dualNumber_hasBijectiveDerivationCoordinates (hfun : HasFunctionalCalculus A)
    (hder : HasBijectiveDerivationCoordinates A) :
    HasBijectiveDerivationCoordinates (DualNumber A) := by
  intro Y φ
  exact ⟨Derivation.Along.coordinates_dual_injective (coordinate Y) φ
      (hder Y (DualNumber.baseAlgHom φ)).1,
    derivationCoordinates_surjective_of_functionalCalculus
      (dualNumber_hasFunctionalCalculus hfun hder) Y φ⟩

/-- If `A` has Cartesian functional calculus, `A[ε]` has it if and only if
`A` has bijective self-valued derivation coordinates. -/
lemma dualNumber_functionalCalculus_iff (hfun : HasFunctionalCalculus A) :
    HasFunctionalCalculus (DualNumber A) ↔ HasBijectiveDerivationCoordinates A :=
  ⟨fun h Y ↦ (DualNumber.bijective_coordinates_iff (hfun Y)).mp (h Y),
    dualNumber_hasFunctionalCalculus hfun⟩

/-- The equivalence
`(Functions Y →ₐ[ℝ] ℝ[ε]) ≃ (Functions Y →ₐ[ℝ] ℝ) × (Functions Y →ₐ[ℝ] ℝ)` given by
`DualNumber.coordinatePairEquiv` and the real coordinate bijections: `F` goes to its
reduction and to the map with `coordinate Y i ↦ (F (coordinate Y i)).snd`. -/
def realKockLawvereEquiv (Y : CartesianSpace) :
    (Functions Y →ₐ[ℝ] DualNumber ℝ) ≃ (Functions Y →ₐ[ℝ] ℝ) × (Functions Y →ₐ[ℝ] ℝ) :=
  DualNumber.coordinatePairEquiv (coordinate Y) (real_hasFunctionalCalculus Y)
    (real_hasBijectiveDerivationCoordinates Y)

/-- The equivalence `(Functions Y →ₐ[ℝ] (Functions X)[ε]) ≃
(Functions Y →ₐ[ℝ] Functions X) × (Functions Y →ₐ[ℝ] Functions X)` given by
`DualNumber.coordinatePairEquiv` and the smooth-function coordinate bijections: `F`
goes to its reduction and to the map with `coordinate Y i ↦ (F (coordinate Y i)).snd`. -/
def smoothKockLawvereEquiv (X Y : CartesianSpace) :
    (Functions Y →ₐ[ℝ] DualNumber (Functions X)) ≃
      (Functions Y →ₐ[ℝ] Functions X) × (Functions Y →ₐ[ℝ] Functions X) :=
  DualNumber.coordinatePairEquiv (coordinate Y) (functions_hasFunctionalCalculus X Y)
    (functions_hasBijectiveDerivationCoordinates X Y)

/-- The equivalence `(Functions Y →ₐ[ℝ] (ℝ[ε])[ε]) ≃
(Functions Y →ₐ[ℝ] ℝ[ε]) × (Functions Y →ₐ[ℝ] ℝ[ε])` associated to the
coordinate bijections of `ℝ[ε]`. -/
def dualNumberKockLawvereEquiv (Y : CartesianSpace) :
    (Functions Y →ₐ[ℝ] DualNumber (DualNumber ℝ)) ≃
      (Functions Y →ₐ[ℝ] DualNumber ℝ) × (Functions Y →ₐ[ℝ] DualNumber ℝ) :=
  DualNumber.coordinatePairEquiv (coordinate Y)
    (dualNumber_hasFunctionalCalculus real_hasFunctionalCalculus
      real_hasBijectiveDerivationCoordinates Y)
    (dualNumber_hasBijectiveDerivationCoordinates real_hasFunctionalCalculus
      real_hasBijectiveDerivationCoordinates Y)

/-- The equivalence `(Functions Y →ₐ[ℝ] A[ε]) ≃
(Functions Y →ₐ[ℝ] A) × (Functions Y →ₐ[ℝ] A)` associated to the algebra-map and
derivation coordinate bijections `hfun` and `hder` on `Y`. The forward map records
reduction and tangent coordinates; the inverse sends `(φ, ψ)` to the map with
`coordinate Y i ↦ (φ (coordinate Y i), ψ (coordinate Y i))`. -/
def kockLawvereCoordinateEquiv (Y : CartesianSpace)
    (hfun : Function.Bijective (AlgHom.coordinates ℝ A (coordinate Y)))
    (hder : ∀ φ : Functions Y →ₐ[ℝ] A,
      Function.Bijective (Derivation.Along.coordinates (coordinate Y) φ)) :
    (Functions Y →ₐ[ℝ] DualNumber A) ≃
      (Functions Y →ₐ[ℝ] A) × (Functions Y →ₐ[ℝ] A) :=
  DualNumber.coordinatePairEquiv (coordinate Y) hfun hder

end SyntheticDifferentialGeometry.Smooth.CartesianSpace
