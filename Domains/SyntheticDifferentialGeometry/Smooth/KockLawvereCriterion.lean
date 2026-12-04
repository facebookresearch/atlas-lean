/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.SyntheticDifferentialGeometry.Smooth.DualPoints
public import MathlibExt.RingTheory.DualNumber.CoordinateClassification

/-!
# Smooth coordinate criteria and their real producers

For a commutative real algebra `A`, Cartesian functional calculus means that
`Functions Y →ₐ[ℝ] A` is bijective with arbitrary coordinate tuples, for every
finite Cartesian space `Y`. Cartesian cotangent freeness means the analogous
bijection for native derivations along every such algebra map. These are
properties of literal coordinate maps, not fields carrying desired instances.

The real field and each smooth-function algebra have both properties, by the
real character and smooth dual-family constructions. For any `A` with functional
calculus, existence of coordinate-prescribed derivations is produced using the
smooth first-jet family on the product of two copies of `Y`. The generic
coordinate classifier then proves that adjoining dual numbers preserves both
properties, and both properties transfer along real-algebra equivalences. The
resulting equivalences classify algebra maps at these stages;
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

/-- Cartesian cotangent freeness of a commutative real algebra `A`: for every
`Y` and `φ : Functions Y →ₐ[ℝ] A`, the map `d ↦ (i ↦ d (coordinate Y i))` from
derivations along `φ` to `Fin Y.dimension → A` is bijective. The derivations are
algebraic, with target action restricted along `φ`. -/
def HasCotangentFreeness (A : Type uA) [CommRing A] [Algebra ℝ A] : Prop :=
  ∀ (Y : CartesianSpace) (φ : Functions Y →ₐ[ℝ] A),
    Function.Bijective (Derivation.Along.coordinates (coordinate Y) φ)

/-- Cartesian functional calculus transfers along a real-algebra equivalence
`e : A ≃ₐ[ℝ] C`; the carriers may lie in different universes. -/
lemma HasFunctionalCalculus.of_algEquiv {A : Type uA} {C : Type uB} [CommRing A] [Algebra ℝ A]
    [CommRing C] [Algebra ℝ C] (e : A ≃ₐ[ℝ] C) (h : HasFunctionalCalculus A) :
    HasFunctionalCalculus C :=
  fun Y ↦ AlgHom.coordinates_bijective_of_algEquiv _ e (h Y)

/-- Cartesian cotangent freeness transfers along a real-algebra equivalence
`e : A ≃ₐ[ℝ] C`; the carriers may lie in different universes. -/
lemma HasCotangentFreeness.of_algEquiv {A : Type uA} {C : Type uB} [CommRing A] [Algebra ℝ A]
    [CommRing C] [Algebra ℝ C] (e : A ≃ₐ[ℝ] C) (h : HasCotangentFreeness A) :
    HasCotangentFreeness C :=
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

/-- Each `Functions X` has Cartesian cotangent freeness. Along `φ`, a tuple `c` is
realized by the tangent coefficient of
`familyJetEval (mapOfAlgHom φ) (mapOfCoordinates X Y c)`. -/
lemma functions_hasCotangentFreeness (X : CartesianSpace) :
    HasCotangentFreeness (Functions X) := by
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

/-- The real field has Cartesian cotangent freeness. Along `φ`, a tuple `c` is
realized by `pointDerivative (pointOfCharacter φ) (WithLp.toLp 2 c)`. -/
lemma real_hasCotangentFreeness : HasCotangentFreeness ℝ := by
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
    (hder : HasCotangentFreeness A) : HasFunctionalCalculus (DualNumber A) :=
  fun Y ↦ DualNumber.bijective_coordinates (hfun Y) (hder Y)

/-- If `A` has both Cartesian coordinate bijections, `A[ε]` has Cartesian
cotangent freeness. -/
lemma dualNumber_hasCotangentFreeness (hfun : HasFunctionalCalculus A)
    (hder : HasCotangentFreeness A) : HasCotangentFreeness (DualNumber A) := by
  intro Y φ
  exact ⟨Derivation.Along.coordinates_dual_injective (coordinate Y)
      (fun ψ ↦ (hder Y ψ).1) φ,
    derivationCoordinates_surjective_of_functionalCalculus
      (dualNumber_hasFunctionalCalculus hfun hder) Y φ⟩

/-- If `A` has Cartesian functional calculus, `A[ε]` has it if and only if `A`
has Cartesian cotangent freeness. -/
lemma dualNumber_functionalCalculus_iff (hfun : HasFunctionalCalculus A) :
    HasFunctionalCalculus (DualNumber A) ↔ HasCotangentFreeness A :=
  ⟨fun h Y ↦ (DualNumber.bijective_coordinates_iff (hfun Y)).mp (h Y),
    dualNumber_hasFunctionalCalculus hfun⟩

/-- The equivalence
`(Functions Y →ₐ[ℝ] ℝ[ε]) ≃ (Functions Y →ₐ[ℝ] ℝ) × (Functions Y →ₐ[ℝ] ℝ)` given by
`DualNumber.coordinatePairEquiv` and the real coordinate bijections: `F` goes to its
reduction and to the map with `coordinate Y i ↦ (F (coordinate Y i)).snd`. -/
def realKockLawvereEquiv (Y : CartesianSpace) :
    (Functions Y →ₐ[ℝ] DualNumber ℝ) ≃ (Functions Y →ₐ[ℝ] ℝ) × (Functions Y →ₐ[ℝ] ℝ) :=
  DualNumber.coordinatePairEquiv (coordinate Y) (real_hasFunctionalCalculus Y)
    (real_hasCotangentFreeness Y)

/-- The equivalence `(Functions Y →ₐ[ℝ] (Functions X)[ε]) ≃
(Functions Y →ₐ[ℝ] Functions X) × (Functions Y →ₐ[ℝ] Functions X)` given by
`DualNumber.coordinatePairEquiv` and the smooth-function coordinate bijections: `F`
goes to its reduction and to the map with `coordinate Y i ↦ (F (coordinate Y i)).snd`. -/
def smoothKockLawvereEquiv (X Y : CartesianSpace) :
    (Functions Y →ₐ[ℝ] DualNumber (Functions X)) ≃
      (Functions Y →ₐ[ℝ] Functions X) × (Functions Y →ₐ[ℝ] Functions X) :=
  DualNumber.coordinatePairEquiv (coordinate Y) (functions_hasFunctionalCalculus X Y)
    (functions_hasCotangentFreeness X Y)

/-- The equivalence `(Functions Y →ₐ[ℝ] (ℝ[ε])[ε]) ≃
(Functions Y →ₐ[ℝ] ℝ[ε]) × (Functions Y →ₐ[ℝ] ℝ[ε])` given by
`DualNumber.coordinatePairEquiv`, with the coordinate bijections of `ℝ[ε]` derived
from those of `ℝ`. -/
def dualNumberKockLawvereEquiv (Y : CartesianSpace) :
    (Functions Y →ₐ[ℝ] DualNumber (DualNumber ℝ)) ≃
      (Functions Y →ₐ[ℝ] DualNumber ℝ) × (Functions Y →ₐ[ℝ] DualNumber ℝ) :=
  DualNumber.coordinatePairEquiv (coordinate Y)
    (dualNumber_hasFunctionalCalculus real_hasFunctionalCalculus real_hasCotangentFreeness Y)
    (dualNumber_hasCotangentFreeness real_hasFunctionalCalculus real_hasCotangentFreeness Y)

/-- For a fixed Cartesian space `Y` and real algebra `A`, assume exactly that
algebra-map coordinates on `Y` and derivation coordinates along each map from
`Functions Y` are bijective. The equivalence from maps into `A[ε]` to pairs
of maps into `A` takes reduction and tangent coordinates; its inverse sends `(φ, ψ)`
to the map with `coordinate Y i ↦ (φ (coordinate Y i), ψ (coordinate Y i))`. No
property at other dimensions or formal site is assumed. -/
def kockLawvereCoordinateEquiv (Y : CartesianSpace)
    (hfun : Function.Bijective (AlgHom.coordinates ℝ A (coordinate Y)))
    (hder : ∀ φ : Functions Y →ₐ[ℝ] A,
      Function.Bijective (Derivation.Along.coordinates (coordinate Y) φ)) :
    (Functions Y →ₐ[ℝ] DualNumber A) ≃
      (Functions Y →ₐ[ℝ] A) × (Functions Y →ₐ[ℝ] A) :=
  DualNumber.coordinatePairEquiv (coordinate Y) hfun hder

end SyntheticDifferentialGeometry.Smooth.CartesianSpace
