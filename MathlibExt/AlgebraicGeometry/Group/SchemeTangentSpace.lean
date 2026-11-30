/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.Basic

/-!
# Tangent spaces of schemes over a field

For a field `k` and a scheme `X` over `k` (an object of `Over (Spec k)`), the tangent space of `X`
at a point `x` is the `k`-linear dual of the cotangent space `𝔪_x/𝔪_x²` of the stalk `𝒪_{X,x}`,
and a morphism `φ : X ⟶ Y` over `k` has a differential `dφ_x : T_x X → T_{φ x} Y`, the dual of
the map of cotangent spaces induced by the stalk map. For a group scheme `G` over `k` (a group
object of `Over (Spec k)`), `T_e G` at the identity is the Lie algebra of `G` as a vector space.

The stalks are `k`-algebras through the structure map (`Scheme.stalkAlgebra`, a local instance),
and the cotangent map is `Ideal.mapCotangent` of the stalk map as a `k`-algebra map.

Reference: J. S. Milne, *Abelian Varieties*, version 2.0, the proof of Theorem I.7.2, p. 33.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits IsLocalRing MonObj

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

-- The structure map `k → 𝒪_{X,x}` of a `k`-scheme.
def Scheme.stalkAlgebraMap (X : Over (Spec (.of k))) (x : X.left) :
    k →+* X.left.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appTop ≫
    X.left.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top _)).hom

private lemma stalkAlgebraMap_cat {X Y : Over (Spec (.of k))} (φ : X ⟶ Y) (x : X.left) :
    (Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appTop ≫
        Y.left.presheaf.germ ⊤ (φ.left x) (TopologicalSpace.Opens.mem_top _) ≫
        φ.left.stalkMap x =
      (Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appTop ≫
        X.left.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top _) := by
  rw [Scheme.Hom.germ_stalkMap, ← Over.w φ, Scheme.Hom.comp_appTop]
  simp only [Category.assoc]
  rfl

-- The stalk maps of a morphism of `k`-schemes commute with the structure maps.
theorem Scheme.stalkMap_comp_stalkAlgebraMap {X Y : Over (Spec (.of k))} (φ : X ⟶ Y)
    (x : X.left) :
    (φ.left.stalkMap x).hom.comp (Scheme.stalkAlgebraMap Y (φ.left x)) =
      Scheme.stalkAlgebraMap X x := by
  unfold Scheme.stalkAlgebraMap
  rw [← CommRingCat.hom_comp, ← stalkAlgebraMap_cat φ x]
  simp only [Category.assoc]

-- The `k`-algebra structure on the stalks of a `k`-scheme; a local instance where it is used.
abbrev Scheme.stalkAlgebra (X : Over (Spec (.of k))) (x : X.left) :
    Algebra k (X.left.presheaf.stalk x) :=
  (Scheme.stalkAlgebraMap X x).toAlgebra

attribute [local instance] Scheme.stalkAlgebra

-- The stalk map of a morphism of `k`-schemes, as a `k`-algebra map.
def Scheme.Hom.stalkAlgHom {X Y : Over (Spec (.of k))} (φ : X ⟶ Y) (x : X.left) :
    Y.left.presheaf.stalk (φ.left x) →ₐ[k] X.left.presheaf.stalk x :=
  { (φ.left.stalkMap x).hom with
    commutes' := fun c => DFunLike.congr_fun (Scheme.stalkMap_comp_stalkAlgebraMap φ x) c }

theorem Scheme.Hom.stalkAlgHom_apply {X Y : Over (Spec (.of k))} (φ : X ⟶ Y) (x : X.left)
    (a : Y.left.presheaf.stalk (φ.left x)) :
    Scheme.Hom.stalkAlgHom φ x a = (φ.left.stalkMap x).hom a :=
  rfl

-- The stalk map is local: it maps the maximal ideal into the maximal ideal.
theorem Scheme.Hom.maximalIdeal_le_comap_stalkAlgHom {X Y : Over (Spec (.of k))} (φ : X ⟶ Y)
    (x : X.left) :
    maximalIdeal (Y.left.presheaf.stalk (φ.left x)) ≤
      (maximalIdeal (X.left.presheaf.stalk x)).comap (Scheme.Hom.stalkAlgHom φ x) := by
  intro a ha
  rw [Ideal.mem_comap, stalkAlgHom_apply, mem_maximalIdeal, mem_nonunits_iff]
  rw [mem_maximalIdeal, mem_nonunits_iff] at ha
  exact fun hu => ha (IsLocalHom.map_nonunit a hu)

-- The map of cotangent spaces `𝔪_{φ x}/𝔪_{φ x}² → 𝔪_x/𝔪_x²` of a morphism of `k`-schemes.
def Scheme.Hom.cotangentMap {X Y : Over (Spec (.of k))} (φ : X ⟶ Y) (x : X.left) :
    CotangentSpace (Y.left.presheaf.stalk (φ.left x)) →ₗ[k]
      CotangentSpace (X.left.presheaf.stalk x) :=
  Ideal.mapCotangent _ _ (Scheme.Hom.stalkAlgHom φ x)
    (Scheme.Hom.maximalIdeal_le_comap_stalkAlgHom φ x)

theorem Scheme.Hom.cotangentMap_toCotangent {X Y : Over (Spec (.of k))} (φ : X ⟶ Y)
    (x : X.left) (m : maximalIdeal (Y.left.presheaf.stalk (φ.left x))) :
    Scheme.Hom.cotangentMap φ x ((maximalIdeal _).toCotangent m) =
      (maximalIdeal _).toCotangent
        ⟨Scheme.Hom.stalkAlgHom φ x m, Scheme.Hom.maximalIdeal_le_comap_stalkAlgHom φ x m.2⟩ :=
  rfl

theorem Scheme.Hom.cotangentMap_comp {X Y Z : Over (Spec (.of k))} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (x : X.left) :
    (Scheme.Hom.cotangentMap (φ ≫ ψ) x :
        CotangentSpace (Z.left.presheaf.stalk (ψ.left (φ.left x))) →ₗ[k] _) =
      Scheme.Hom.cotangentMap φ x ∘ₗ Scheme.Hom.cotangentMap ψ (φ.left x) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨m, rfl⟩ := Ideal.toCotangent_surjective _ v
  change (maximalIdeal _).toCotangent _ = (maximalIdeal _).toCotangent _
  congr 1
  apply Subtype.ext
  exact DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp φ.left ψ.left x)) m.1

theorem Scheme.Hom.cotangentMap_id (X : Over (Spec (.of k))) (x : X.left) :
    (Scheme.Hom.cotangentMap (𝟙 X) x :
        CotangentSpace (X.left.presheaf.stalk x) →ₗ[k] _) = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨m, rfl⟩ := Ideal.toCotangent_surjective _ v
  change (maximalIdeal _).toCotangent _ = (maximalIdeal _).toCotangent _
  congr 1
  apply Subtype.ext
  exact DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_id X.left x)) m.1

/-- **The tangent space of a `k`-scheme at a point.** For a field `k`, a scheme `X` over `k` and a
point `x` of `X`, the tangent space `T_x X` is the `k`-linear dual of the cotangent space
`𝔪_x/𝔪_x²` of the local ring `𝒪_{X,x}`, a `k`-algebra through the structure map of `X`. -/
abbrev Scheme.tangentSpace (X : Over (Spec (.of k))) (x : X.left) : Type u :=
  Module.Dual k (CotangentSpace (X.left.presheaf.stalk x))

/-- **The differential of a morphism of `k`-schemes.** For a morphism `φ : X → Y` of schemes over
a field `k` and a point `x` of `X`, the differential `dφ_x : T_x X → T_{φ(x)} Y` is the `k`-linear
dual of the map of cotangent spaces `𝔪_{φ(x)}/𝔪_{φ(x)}² → 𝔪_x/𝔪_x²` induced by the local
homomorphism of stalks `𝒪_{Y,φ(x)} → 𝒪_{X,x}`. -/
def Scheme.Hom.differential {X Y : Over (Spec (.of k))} (φ : X ⟶ Y) (x : X.left) :
    Scheme.tangentSpace X x →ₗ[k] Scheme.tangentSpace Y (φ.left x) :=
  (Scheme.Hom.cotangentMap φ x).dualMap

-- The chain rule: `d(ψ ∘ φ)_x = dψ_{φ x} ∘ dφ_x`.
theorem Scheme.Hom.differential_comp {X Y Z : Over (Spec (.of k))} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (x : X.left) :
    (Scheme.Hom.differential (φ ≫ ψ) x :
        Scheme.tangentSpace X x →ₗ[k] Scheme.tangentSpace Z (ψ.left (φ.left x))) =
      Scheme.Hom.differential ψ (φ.left x) ∘ₗ Scheme.Hom.differential φ x := by
  refine LinearMap.ext fun f => LinearMap.ext fun v => ?_
  exact congrArg f (LinearMap.congr_fun (cotangentMap_comp φ ψ x) v)

-- `d(id)_x = id`.
theorem Scheme.Hom.differential_id (X : Over (Spec (.of k))) (x : X.left) :
    (Scheme.Hom.differential (𝟙 X) x : Scheme.tangentSpace X x →ₗ[k] Scheme.tangentSpace X x) =
      LinearMap.id := by
  refine LinearMap.ext fun f => LinearMap.ext fun v => ?_
  exact congrArg f (LinearMap.congr_fun (cotangentMap_id X x) v)

-- The identification of tangent spaces at equal points.
def Scheme.tangentSpaceCongr {X : Over (Spec (.of k))} {x y : X.left} (h : x = y) :
    Scheme.tangentSpace X x ≃ₗ[k] Scheme.tangentSpace X y := by
  subst h
  exact LinearEquiv.refl k _

theorem Scheme.tangentSpaceCongr_rfl {X : Over (Spec (.of k))} (x : X.left) :
    Scheme.tangentSpaceCongr (rfl : x = x) = LinearEquiv.refl k _ :=
  rfl

-- The underlying point of a `k`-point `p : Spec k → X` of a `k`-scheme.
def Scheme.pointOfSection {X : Over (Spec (.of k))}
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ X) : X.left :=
  p.left (IsLocalRing.closedPoint k)

-- The tangent space `Lie(G) = T_e G` of a group scheme over `k` at its identity.
abbrev GrpObj.lie (G : Over (Spec (.of k))) [GrpObj G] : Type u :=
  Scheme.tangentSpace G (Scheme.pointOfSection η[G])

-- The cotangent space of `Spec k` at any point is zero.
private lemma subsingleton_cotangentSpace_spec (q : ↥(Spec (.of k))) :
    Subsingleton (CotangentSpace ((Spec (.of k)).presheaf.stalk q)) := by
  let q' : PrimeSpectrum k := q
  let e := (Spec.stalkIso (.of k) q').commRingCatIsoToRingEquiv
  have hb : Function.Bijective (algebraMap k (Localization.AtPrime q'.asIdeal)) :=
    IsField.localization_map_bijective (M := q'.asIdeal.primeCompl)
      (fun h => h q'.asIdeal.zero_mem) (Field.toIsField k)
  have hzero : ∀ m ∈ maximalIdeal ((Spec (.of k)).presheaf.stalk q), m = 0 := by
    intro m hm
    obtain ⟨c, hc⟩ := hb.2 (e m)
    by_contra hne
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hne (e.injective (by rw [← hc, map_zero, map_zero]))
    have hu : IsUnit m := by
      have : IsUnit (e m) := by
        rw [← hc]
        exact (IsUnit.mk0 c hc0).map _
      simpa using this.map e.symm
    exact (mem_maximalIdeal _).1 hm hu
  refine ⟨fun a b => ?_⟩
  obtain ⟨m, rfl⟩ := Ideal.toCotangent_surjective _ a
  obtain ⟨n, rfl⟩ := Ideal.toCotangent_surjective _ b
  rw [show m = 0 from Subtype.ext (hzero m m.2), show n = 0 from Subtype.ext (hzero n n.2)]

-- A morphism of `k`-schemes that factors through a `k`-point has zero differential.
theorem Scheme.Hom.differential_eq_zero_of_factors {X Y : Over (Spec (.of k))}
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ Y) (x : X.left) :
    Scheme.Hom.differential (toUnit X ≫ p) x = 0 := by
  have hsub : Subsingleton (CotangentSpace
      ((𝟙_ (Over (Spec (.of k)))).left.presheaf.stalk ((toUnit X).left x))) :=
    subsingleton_cotangentSpace_spec ((toUnit X).left x)
  have h0 : ∀ v, Scheme.Hom.differential (toUnit X) x v = 0 := fun v =>
    LinearMap.ext fun w => by rw [Subsingleton.elim w 0, map_zero, LinearMap.zero_apply]
  refine LinearMap.ext fun v => ?_
  refine (LinearMap.congr_fun (differential_comp (toUnit X) p x) v).trans ?_
  change Scheme.Hom.differential p ((toUnit X).left x)
      (Scheme.Hom.differential (toUnit X) x v) = 0
  rw [h0, map_zero]

end AlgebraicGeometry
