/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Degree

/-!
# Suspension, reflections and the antipodal map in degree theory

For a self-map $f$ of the sphere $S^m$, its suspension $Sf$ is the induced self-map of the
unreduced suspension of $S^m$, identified with $S^{m+1}$. We show that suspension preserves
the degree endomorphism, that the reflection of $S^n$ negating one coordinate of
$\mathbb{R}^{n+1}$ has degree $-1$, and that the antipodal map of $S^n$ has degree
$(-1)^{n+1}$, for reduced singular homology with coefficients in any abelian group.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2, properties
  (e) and (f), p. 134 and Proposition 2.33, p. 137. Page numbers here are those of that edition.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

universe w u v

namespace TopPair.HomologyTheoryData.IsExact

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Naturality of the suspension isomorphism in unpointed maps. For a homology theory $E$
that is exact, excisive and homotopy invariant, pointed spaces $X$, $Y$ and a continuous map
$f \colon X \to Y$ that need not preserve basepoints, the reduced suspension isomorphism
$\tilde E_n(\Sigma X) \cong \tilde E_{n-1}(X)$ followed by the inclusion
$\tilde E_{n-1}(X) \to E_{n-1}(X)$ commutes with the maps induced by $\Sigma f$ and $f$. -/
private theorem reducedSuspension_comp_reducedToPointedH_natural
    (E : HomologyTheoryData.{w} C) [E.IsExcisive] [E.IsExact] [E.IsHomotopyInvariant]
    (n : ℤ) {X Y : PointedTopCat.{w}} (f : X.right ⟶ Y.right) :
    (E.reducedH n).map (TopCat.suspensionFunctor.map f) ≫
        (reducedSuspensionNatIso E n).hom.app Y ≫ (reducedToPointedH E (n - 1)).app Y =
      (reducedSuspensionNatIso E n).hom.app X ≫ (reducedToPointedH E (n - 1)).app X ≫
        (E.H (n - 1)).map f := by
  let PX := AlgebraicTopology.topTriplePair12.obj (TopCat.pointedConeTripleFunctor.obj X)
  let PY := AlgebraicTopology.topTriplePair12.obj (TopCat.pointedConeTripleFunctor.obj Y)
  let Cf : PX ⟶ PY := TopPair.ofHom (TopCat.coneMap f) f (TopCat.coneBase_naturality f).symm
  have h1 : (conePairToSuspensionPairNatIso E n).hom.app X ≫
        (E.reducedH n).map (TopCat.suspensionFunctor.map f) =
      (E.Hₚ n).map Cf ≫ (conePairToSuspensionPairNatIso E n).hom.app Y := by
    change (E.Hₚ n).map _ ≫ (E.Hₚ n).map _ = (E.Hₚ n).map _ ≫ (E.Hₚ n).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply MorphismProperty.Arrow.Hom.ext
    · apply TopCat.isTerminalPUnit.hom_ext
    · exact (TopCat.coneToSuspension_naturality f).symm
  have h2 := E.boundary_naturality n Cf
  simp only [reducedSuspensionNatIso_hom_app, Category.assoc]
  erw [pointedConeRelativeReducedNatIso_hom_app_comp_reducedToPointedH,
    pointedConeRelativeReducedNatIso_hom_app_comp_reducedToPointedH_assoc]
  have key : ∀ {A B A' B' D D' : C} (αX : A ≅ B) (αY : A' ≅ B') (s : B ⟶ B') (c : A ⟶ A')
      (bX : A ⟶ D) (bY : A' ⟶ D') (g : D ⟶ D'),
      αX.hom ≫ s = c ≫ αY.hom → c ≫ bY = bX ≫ g → s ≫ αY.inv ≫ bY = αX.inv ≫ bX ≫ g := by
    intro A B A' B' D D' αX αY s c bX bY g hs hc
    rw [← cancel_epi αX.hom, reassoc_of% hs]
    simpa using hc
  exact key ((conePairToSuspensionPairNatIso E n).app X)
    ((conePairToSuspensionPairNatIso E n).app Y) _ _ _ _ _ h1 h2

end TopPair.HomologyTheoryData.IsExact

namespace TopCat

/-- **Suspension of a self-map of a sphere.** For a continuous map $f \colon S^m \to S^m$, the
self-map $Sf$ of $S^{m+1}$ obtained from the induced map of the unreduced suspension of $S^m$
through the standard homeomorphism of that suspension with $S^{m+1}$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, the suspension in Proposition 2.33, p. 137. -/
noncomputable def sphereSuspensionHom (m : ℕ) (f : TopCat.sphere.{u} m ⟶ TopCat.sphere.{u} m) :
    TopCat.sphere.{u} (m + 1) ⟶ TopCat.sphere.{u} (m + 1) :=
  (suspensionSphereIso.{u} m).inv ≫ (suspensionFunctor.map f).right ≫
    (suspensionSphereIso.{u} m).hom

/-- The suspension of a sphere self-map as a pointed map. -/
private noncomputable def pointedSphereSuspensionHom (m : ℕ)
    (f : TopCat.sphere.{u} m ⟶ TopCat.sphere.{u} m) :
    TopCat.pointedSphere.{u} (m + 1) ⟶ TopCat.pointedSphere.{u} (m + 1) :=
  (suspensionSpherePointedIso.{u} m).inv ≫ suspensionFunctor.map f ≫
    (suspensionSpherePointedIso.{u} m).hom

private theorem pointedSphereSuspensionHom_right (m : ℕ)
    (f : TopCat.sphere.{u} m ⟶ TopCat.sphere.{u} m) :
    (pointedSphereSuspensionHom m f).right = sphereSuspensionHom m f := by
  have key : ∀ {A B : TopCat.{u}} (e : A ≅ B) (g : B ⟶ A), g ≫ e.hom = 𝟙 B → g = e.inv := by
    intro A B e g hg
    rw [← Category.comp_id g, ← e.hom_inv_id, ← Category.assoc, hg, Category.id_comp]
  have h1' := (Under.comp_right (f := (suspensionSpherePointedIso.{u} m).inv)
    (g := (suspensionSpherePointedIso.{u} m).hom)).symm.trans
      ((congrArg Under.Hom.right (suspensionSpherePointedIso.{u} m).inv_hom_id).trans
        (Under.id_right _))
  have key2 : ∀ {A B : TopCat.{u}} (g : B ⟶ A) (x y : A ⟶ B), x = y → g ≫ y = 𝟙 B →
      g ≫ x = 𝟙 B := by
    intro A B g x y hxy hg
    rw [hxy, hg]
  have h : (suspensionSpherePointedIso.{u} m).inv.right = (suspensionSphereIso.{u} m).inv :=
    key (suspensionSphereIso.{u} m) _ (key2 _ _ _ ((suspensionSphereIso_hom m).trans
      (suspensionSpherePointedIso_hom_right m).symm) h1')
  simp only [pointedSphereSuspensionHom, sphereSuspensionHom, Under.comp_right, h,
    suspensionSpherePointedIso_hom_right, suspensionSphereIso_hom]
  rfl

private theorem suspensionCylinder_eq (m : ℕ) :
    suspensionCylinder.{u} m = coneCylinder (TopCat.sphere.{u} m) ≫
      pushout.inr (isTerminalPUnit.from (TopCat.sphere.{u} m))
        (coneBase (TopCat.sphere.{u} m)) := by
  have key : ∀ {A P Q Z : TopCat.{u}} (a b : A ⟶ P) (e : P ≅ Q) (h' : P ⟶ Q) (z : A ⟶ Q),
      e.hom = h' → a ≫ h' = z → b ≫ h' = z → a = b := by
    intro A P Q Z a b e h' z he ha hb
    rw [← Iso.cancel_iso_hom_right _ _ e, he, ha, hb]
  exact key (Z := TopCat.of PUnit) _ _ (suspensionSphereIso.{u} m) _ _ (suspensionSphereIso_hom m)
    (suspensionCylinder_suspensionSphereMap m)
    ((Category.assoc _ _ _).trans ((congrArg (coneCylinder (TopCat.sphere.{u} m) ≫ ·)
      (suspensionInr_suspensionSphereMap m)).trans (coneCylinder_sphereConeMap m)))

private theorem suspensionCylinder_suspensionFunctor_map (m : ℕ)
    (f : TopCat.sphere.{u} m ⟶ TopCat.sphere.{u} m) :
    suspensionCylinder.{u} m ≫ (suspensionFunctor.map f).right =
      (f ▷ TopCat.I) ≫ suspensionCylinder.{u} m := by
  rw [suspensionCylinder_eq, suspensionFunctor_map_right]
  have key : ∀ {A B D : TopCat.{u}} (a : A ⟶ B) (b : B ⟶ D) (M : D ⟶ D) (c : B ⟶ B)
      (w : A ⟶ A) (_ : b ≫ M = c ≫ b) (_ : a ≫ c = w ≫ a), (a ≫ b) ≫ M = w ≫ a ≫ b := by
    intro A B D a b M c w h1 h2
    rw [Category.assoc, h1, reassoc_of% h2]
  exact key _ _ _ _ _ (mappingConeMap_inr (terminalArrowFunctor.map f))
    (coneCylinder_naturality f)

private theorem sphereSuspensionHom_eq_of_cylinder (m : ℕ)
    (f : TopCat.sphere.{u} m ⟶ TopCat.sphere.{u} m)
    (g : TopCat.sphere.{u} (m + 1) ⟶ TopCat.sphere.{u} (m + 1))
    (h : (f ▷ TopCat.I) ≫ sphereSuspensionCylinderMap.{u} m =
      sphereSuspensionCylinderMap.{u} m ≫ g) :
    sphereSuspensionHom m f = g := by
  have hepi : Epi (suspensionCylinder.{u} m) :=
    (TopCat.epi_iff_surjective _).2 (suspensionCylinder_surjective m)
  have key : ∀ {A S S' : TopCat.{u}} (e : S ≅ S') (q : A ⟶ S) (sf : S ⟶ S) (w : A ⟶ A)
      (cyl : A ⟶ S') (g : S' ⟶ S'), Epi q → q ≫ sf = w ≫ q → q ≫ e.hom = cyl →
      w ≫ cyl = cyl ≫ g → e.inv ≫ sf ≫ e.hom = g := by
    intro A S S' e q sf w cyl g hq h1 h2 h3
    rw [Iso.inv_comp_eq, ← cancel_epi q, reassoc_of% h1, reassoc_of% h2, h2, h3]
  exact key (suspensionSphereIso.{u} m) _ _ _ _ g hepi
    (suspensionCylinder_suspensionFunctor_map m f)
    (by rw [suspensionSphereIso_hom]; exact suspensionCylinder_suspensionSphereMap m) h

/-- **Self-map of a sphere induced by a linear isometry.** For a linear isometry
$L$ of $\mathbb{R}^{n+1}$, the self-map $x \mapsto L(x)$ of the unit sphere $S^n$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, properties (e) and (f), p. 134, for reflections and the antipodal map. -/
noncomputable def sphereMapOfLinearIsometry (n : ℕ)
    (L : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    TopCat.sphere.{u} n ⟶ TopCat.sphere.{u} n :=
  TopCat.ofHom
    { toFun := fun x => ULift.up ⟨L x.down.1, by
        have := x.down.2
        simp only [mem_sphere_iff_norm, sub_zero] at this ⊢
        rw [L.norm_map, this]⟩
      continuous_toFun := by
        apply continuous_uliftUp.comp
        apply Continuous.subtype_mk
        exact L.continuous.comp (continuous_subtype_val.comp continuous_uliftDown) }

private theorem sphereMapOfLinearIsometry_apply (n : ℕ)
    (L : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : TopCat.sphere.{u} n) :
    ((sphereMapOfLinearIsometry n L x).down : EuclideanSpace ℝ (Fin (n + 1))) = L x.down := rfl

/-- **Negation of a set of coordinates.** For a set $S$ of indices in $\{0, \dots, n\}$, the linear
isometry of $\mathbb{R}^{n+1}$ that negates the coordinates with index in $S$ and fixes the
others.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, proof of property (f), p. 134, for the single-coordinate reflections. -/
noncomputable def coordinateNegation (n : ℕ) (S : Finset (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun j => if j ∈ S then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private theorem coordinateNegation_apply (n : ℕ) (S : Finset (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    coordinateNegation n S x j = if j ∈ S then -x j else x j := by
  simp only [coordinateNegation, LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs <;> simp

end TopCat

namespace AlgebraicTopology

private theorem comm_chain {C : Type u} [Category.{v} C]
    {A0 A1 A2 A3 A4 A5 D0 D1 D2 : C}
    (NY : A0 ⟶ A1) (me : A1 ⟶ A2) (ψ : A2 ⟶ A3) (d : A3 ⟶ A4) (NXinv : A4 ⟶ A5)
    (HSf : A0 ⟶ A0) (mSf : A1 ⟶ A1) (mSusp : A2 ⟶ A2) (Hf : A5 ⟶ A5)
    (Hint : D0 ⟶ D0) (Hint' : D1 ⟶ D1) (Hf' : D2 ⟶ D2)
    (r : A3 ⟶ D0) (r' : A4 ⟶ D1) (c : D0 ⟶ D1) (ι : A5 ⟶ D2) (s : D1 ⟶ D2) (hι : Mono ι)
    (F1 : HSf ≫ NY = NY ≫ mSf) (F2 : mSf ≫ me = me ≫ mSusp)
    (F3 : mSusp ≫ ψ ≫ r = ψ ≫ r ≫ Hint) (F4 : d ≫ r' = r ≫ c)
    (F5 : NXinv ≫ ι = r' ≫ s) (F6 : Hf ≫ ι = ι ≫ Hf')
    (F7 : Hint ≫ c = c ≫ Hint') (F8 : Hint' ≫ s = s ≫ Hf') :
    HSf ≫ NY ≫ me ≫ ψ ≫ d ≫ NXinv = (NY ≫ me ≫ ψ ≫ d ≫ NXinv) ≫ Hf := by
  rw [← cancel_mono ι]
  simp only [Category.assoc, F6, F5, reassoc_of% F5, reassoc_of% F4]
  rw [reassoc_of% F1, reassoc_of% F2, reassoc_of% F3, reassoc_of% F7, F8]

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [AB4OfSize.{w} C]
  (R : C) [hExcisive : (singularHomologyIntData.{w, v, u} C R :
      TopPair.HomologyTheoryData.{w} C).IsExcisive]

private theorem natToInt_inv_comp_ι (X : PointedTopCat.{w}) (k : ℕ) :
    (reducedSingularHomologyNatToIntObjIso C R k X).inv ≫
        (reducedSingularHomologyι C R k).app X.right =
      (TopPair.HomologyTheoryData.IsExact.reducedToPointedH
          (singularHomologyIntTheory (C := C) R).obj (k : ℤ)).app X ≫
        (singularHomologyNatToIntIso C R k).hom.app X.right := by
  have key : ∀ {A B D D' : C} (e : A ≅ B) (r : B ⟶ D) (i : A ⟶ D') (s : D ≅ D'),
      e.hom ≫ r = i ≫ s.inv → e.inv ≫ i = r ≫ s.hom := by
    intro A B D D' e r i s h
    rw [Iso.inv_comp_eq, reassoc_of% h]; simp
  exact key _ _ _ ((singularHomologyNatToIntIso C R k).app X.right)
    (reducedSingularHomologyNatToIntObjIso_hom_comp_reducedToPointedH C R k X)


private theorem reducedSphereSuspensionIso_hom_eq (m k : ℕ) :
    (reducedSphereSuspensionIso.{w, v, u} (C := C) R m k).hom =
    (reducedSingularHomologyNatToIntObjIso C R (k + 1) (TopCat.pointedSphere.{w} (m + 1))).hom ≫
      ((singularHomologyIntTheory (C := C) R).reducedH ((k + 1 : ℕ) : ℤ)).map
        (TopCat.suspensionSpherePointedIso.{w} m).inv ≫
      ((singularHomologyIntTheory (C := C) R).reducedSuspensionNatIso
        ((k + 1 : ℕ) : ℤ)).hom.app (TopCat.pointedSphere.{w} m) ≫
      eqToHom (congrArg (fun z => ((singularHomologyIntTheory (C := C) R).reducedH z).obj
        (TopCat.pointedSphere.{w} m)) (by omega : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ))) ≫
      (reducedSingularHomologyNatToIntObjIso C R k (TopCat.pointedSphere.{w} m)).inv := rfl

omit [Abelian C] [HasCoproducts.{w} C] [AB4OfSize.{w} C] in
private theorem eqToHom_family_comm {A B : ℤ → C} (φ : ∀ z, A z ⟶ B z) {i j : ℤ} (h : i = j) :
    φ i ≫ eqToHom (congrArg B h) = eqToHom (congrArg A h) ≫ φ j := by
  subst h; simp

/-- The sphere suspension isomorphism commutes with suspended maps. For a continuous map
$f \colon S^m \to S^m$ with suspension $Sf \colon S^{m+1} \to S^{m+1}$, the reduced suspension
isomorphism $\tilde H_{k+1}(S^{m+1}; R) \cong \tilde H_k(S^m; R)$ intertwines the maps induced
by $Sf$ and by $f$, for every $k$. -/
private theorem reducedSphereSuspensionIso_hom_naturality (m k : ℕ)
    (f : TopCat.sphere.{w} m ⟶ TopCat.sphere.{w} m) :
    (reducedSingularHomologyFunctor C R (k + 1)).map (TopCat.sphereSuspensionHom m f) ≫
        (reducedSphereSuspensionIso.{w, v, u} (C := C) R m k).hom =
      (reducedSphereSuspensionIso.{w, v, u} (C := C) R m k).hom ≫
        (reducedSingularHomologyFunctor C R k).map f := by
  let E := singularHomologyIntTheory (C := C) R
  let X := TopCat.pointedSphere.{w} m
  let Y := TopCat.pointedSphere.{w} (m + 1)
  let n : ℤ := ((k + 1 : ℕ) : ℤ)
  have h : n - 1 = (k : ℤ) := by omega
  have F1 := reducedSingularHomologyNatToIntObjIso_hom_naturality C R (k + 1)
    (TopCat.pointedSphereSuspensionHom m f)
  rw [TopCat.pointedSphereSuspensionHom_right] at F1
  have F2 : (E.reducedH n).map (TopCat.pointedSphereSuspensionHom m f) ≫
      (E.reducedH n).map (TopCat.suspensionSpherePointedIso.{w} m).inv =
      (E.reducedH n).map (TopCat.suspensionSpherePointedIso.{w} m).inv ≫
        (E.reducedH n).map (TopCat.suspensionFunctor.map f) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    simp [TopCat.pointedSphereSuspensionHom]
  have F3 :=
    TopPair.HomologyTheoryData.IsExact.reducedSuspension_comp_reducedToPointedH_natural
    E.obj n (X := X) (Y := X) f
  have F4 := eqToHom_family_comm
    (fun z => (TopPair.HomologyTheoryData.IsExact.reducedToPointedH E.obj z).app X) h
  have F5 := natToInt_inv_comp_ι R X k
  have F6 := (reducedSingularHomologyι C R k).naturality f
  have F7 := eqToHom_family_comm (fun z => (E.H z).map f) h
  have F8 := (singularHomologyNatToIntIso C R k).hom.naturality f
  have hι : Mono ((reducedSingularHomologyι C R k).app X.right) := by
    rw [← reducedSingularHomologyObjIso_hom_ι]
    infer_instance
  rw [reducedSphereSuspensionIso_hom_eq]
  exact comm_chain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hι F1 F2 F3 F4.symm F5 F6 F7 F8

end AlgebraicTopology

namespace TopCat

private theorem sphereMapOfLinearIsometry_comp (n : ℕ)
    (L M : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    sphereMapOfLinearIsometry.{u} n L ≫ sphereMapOfLinearIsometry.{u} n M =
      sphereMapOfLinearIsometry.{u} n (M.comp L) := rfl

private theorem sphereMapOfLinearIsometry_ext (n : ℕ)
    {L M : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ x j, L x j = M x j) :
    sphereMapOfLinearIsometry.{u} n L = sphereMapOfLinearIsometry.{u} n M := by
  have : L = M := by
    ext x j
    exact h x j
  rw [this]

private theorem sphereMapOfLinearIsometry_id (n : ℕ) :
    sphereMapOfLinearIsometry.{u} n (LinearIsometry.id) = 𝟙 _ := rfl

private theorem coordinateNegation_finAddEquivProd_symm (m : ℕ) (i : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin (m + 1))) (y : EuclideanSpace ℝ (Fin 1)) :
    coordinateNegation (m + 1) {i.castSucc} (EuclideanSpace.finAddEquivProd.symm (x, y)) =
      EuclideanSpace.finAddEquivProd.symm (coordinateNegation m {i} x, y) := by
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [coordinateNegation_apply]
    simp [(Fin.castSucc_lt_last i).ne', EuclideanSpace.finAddEquivProd]
  · rw [coordinateNegation_apply]
    simp only [Finset.mem_singleton, Fin.castSucc_inj]
    have h1 : (EuclideanSpace.finAddEquivProd.symm (x, y) : EuclideanSpace ℝ (Fin (m + 1 + 1)))
        j.castSucc = x j := by
      simp [EuclideanSpace.finAddEquivProd]
    have h2 : (EuclideanSpace.finAddEquivProd.symm (coordinateNegation m {i} x, y) :
        EuclideanSpace ℝ (Fin (m + 1 + 1))) j.castSucc = coordinateNegation m {i} x j := by
      simp [EuclideanSpace.finAddEquivProd]
    rw [h1, h2, coordinateNegation_apply]
    simp

private theorem sphereSuspensionHom_reflection (m : ℕ) (i : Fin (m + 1)) :
    sphereSuspensionHom m
        (sphereMapOfLinearIsometry.{u} m (coordinateNegation m {i}).toLinearIsometry) =
      sphereMapOfLinearIsometry.{u} (m + 1)
        (coordinateNegation (m + 1) {i.castSucc}).toLinearIsometry := by
  apply sphereSuspensionHom_eq_of_cylinder
  ext p
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, sphereSuspensionCylinderMap_apply,
    sphereSuspensionCylinderMap_apply]
  apply ULift.down_injective
  apply Subtype.ext
  change (EuclideanSpace.finAddEquivProd.symm ((2 * Real.sqrt ((TopCat.I.homeomorph p.2 : ℝ) *
      (1 - (TopCat.I.homeomorph p.2 : ℝ)))) • coordinateNegation m {i} p.1.down.1,
      WithLp.toLp 2 (fun _ : Fin 1 => 2 * (TopCat.I.homeomorph p.2 : ℝ) - 1))) =
    coordinateNegation (m + 1) {i.castSucc} (EuclideanSpace.finAddEquivProd.symm
      ((2 * Real.sqrt ((TopCat.I.homeomorph p.2 : ℝ) * (1 - (TopCat.I.homeomorph p.2 : ℝ)))) •
        p.1.down.1, WithLp.toLp 2 (fun _ : Fin 1 => 2 * (TopCat.I.homeomorph p.2 : ℝ) - 1)))
  rw [coordinateNegation_finAddEquivProd_symm, LinearIsometryEquiv.map_smul]

private theorem sphereMapOfLinearIsometry_negation_zero :
    sphereMapOfLinearIsometry.{u} 0 (coordinateNegation 0 {0}).toLinearIsometry =
      AlgebraicTopology.sphereAntipodalMap.{u} 0 := by
  ext x
  apply ULift.down_injective
  apply Subtype.ext
  ext j
  fin_cases j
  change coordinateNegation 0 {0} x.down.1 0 = -(x.down.1 0)
  simp [coordinateNegation_apply]

private theorem sphereMapOfLinearIsometry_negation_univ (n : ℕ) :
    sphereMapOfLinearIsometry.{u} n (coordinateNegation n Finset.univ).toLinearIsometry =
      AlgebraicTopology.sphereAntipodalMap.{u} n := by
  ext x
  apply ULift.down_injective
  apply Subtype.ext
  ext j
  change coordinateNegation n Finset.univ x.down.1 j = -(x.down.1 j)
  simp [coordinateNegation_apply]

/-- Swapping the coordinates `0` and `i`. -/
private noncomputable def coordinateSwap (n : ℕ) (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 i)).toLinearIsometry

private theorem coordinateSwap_apply (n : ℕ) (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    coordinateSwap n i x j = x (Equiv.swap 0 i j) := by
  simp [coordinateSwap, Equiv.piCongrLeft']

private theorem coordinateSwap_comp_self (n : ℕ) (i : Fin (n + 1)) :
    sphereMapOfLinearIsometry.{u} n (coordinateSwap n i) ≫
      sphereMapOfLinearIsometry.{u} n (coordinateSwap n i) = 𝟙 _ := by
  rw [sphereMapOfLinearIsometry_comp, ← sphereMapOfLinearIsometry_id]
  apply sphereMapOfLinearIsometry_ext
  intro x j
  simp [coordinateSwap_apply]

private theorem negation_singleton_eq_conj (n : ℕ) (i : Fin (n + 1)) :
    sphereMapOfLinearIsometry.{u} n (coordinateNegation n {i}).toLinearIsometry =
      sphereMapOfLinearIsometry.{u} n (coordinateSwap n i) ≫
        sphereMapOfLinearIsometry.{u} n (coordinateNegation n {0}).toLinearIsometry ≫
          sphereMapOfLinearIsometry.{u} n (coordinateSwap n i) := by
  rw [sphereMapOfLinearIsometry_comp, sphereMapOfLinearIsometry_comp]
  apply sphereMapOfLinearIsometry_ext
  intro x j
  change coordinateNegation n {i} x j =
    coordinateSwap n i (coordinateNegation n {0} (coordinateSwap n i x)) j
  rw [coordinateNegation_apply, coordinateSwap_apply, coordinateNegation_apply,
    coordinateSwap_apply]
  simp only [Finset.mem_singleton, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private theorem negation_insert (n : ℕ) (S : Finset (Fin (n + 1))) (i : Fin (n + 1))
    (hi : i ∉ S) :
    sphereMapOfLinearIsometry.{u} n (coordinateNegation n (insert i S)).toLinearIsometry =
      sphereMapOfLinearIsometry.{u} n (coordinateNegation n S).toLinearIsometry ≫
        sphereMapOfLinearIsometry.{u} n (coordinateNegation n {i}).toLinearIsometry := by
  rw [sphereMapOfLinearIsometry_comp]
  apply sphereMapOfLinearIsometry_ext
  intro x j
  change coordinateNegation n (insert i S) x j =
    coordinateNegation n {i} (coordinateNegation n S x) j
  rw [coordinateNegation_apply, coordinateNegation_apply, coordinateNegation_apply]
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · simp [hj]

private theorem negation_empty (n : ℕ) :
    sphereMapOfLinearIsometry.{u} n (coordinateNegation n ∅).toLinearIsometry = 𝟙 _ := by
  rw [← sphereMapOfLinearIsometry_id]
  apply sphereMapOfLinearIsometry_ext
  intro x j
  change coordinateNegation n ∅ x j = x j
  rw [coordinateNegation_apply]
  simp

end TopCat

namespace AlgebraicTopology

/-- **Suspension preserves degree.** For every abelian group $R$, every $m \ge 0$ and every
continuous map $f \colon S^m \to S^m$, the suspension $Sf \colon S^{m+1} \to S^{m+1}$ induces on
$\tilde H_{m+1}(S^{m+1}; R) \cong R$ the same endomorphism of $R$ as $f$ induces on
$\tilde H_m(S^m; R) \cong R$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Proposition 2.33, p. 137, for integral degree. -/
theorem reducedSphereDegreeEndomorphism_sphereSuspensionHom (R : AddCommGrpCat.{0}) (m : ℕ)
    (f : TopCat.sphere.{0} m ⟶ TopCat.sphere.{0} m) :
    reducedSphereDegreeEndomorphism R (m + 1) (TopCat.sphereSuspensionHom m f) =
      reducedSphereDegreeEndomorphism R m f := by
  unfold reducedSphereDegreeEndomorphism
  rw [reducedSphereHomologyIso_succ]
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% (reducedSphereSuspensionIso_hom_naturality R m m f)]
  simp

private theorem reducedSphereDegreeEndomorphism_negation_zero (R : AddCommGrpCat.{0}) (n : ℕ) :
    reducedSphereDegreeEndomorphism R n
        (TopCat.sphereMapOfLinearIsometry n (TopCat.coordinateNegation n {0}).toLinearIsometry) =
      -𝟙 R := by
  induction n with
  | zero =>
    rw [TopCat.sphereMapOfLinearIsometry_negation_zero]
    unfold reducedSphereDegreeEndomorphism
    rw [reducedSphereHomologyIso_zero,
      reducedSingularHomologyMap_sphereAntipodal_comp_sphereZeroReducedH0Iso_hom]
    simp
  | succ n ih =>
    have h := TopCat.sphereSuspensionHom_reflection.{0} n 0
    rw [Fin.castSucc_zero] at h
    rw [← h, reducedSphereDegreeEndomorphism_sphereSuspensionHom, ih]

/-- **A coordinate reflection has degree $-1$.** For every abelian group $R$, every $n \ge 0$
and every index $i \in \{0, \dots, n\}$, the reflection of $S^n \subset \mathbb{R}^{n+1}$ that
negates the $i$-th coordinate induces $-1$ on $\tilde H_n(S^n; R) \cong R$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, property (e), p. 134, for integral degree in positive dimensions. -/
theorem reducedSphereDegreeEndomorphism_coordinateReflection (R : AddCommGrpCat.{0}) (n : ℕ)
    (i : Fin (n + 1)) :
    reducedSphereDegreeEndomorphism R n
        (TopCat.sphereMapOfLinearIsometry n (TopCat.coordinateNegation n {i}).toLinearIsometry) =
      -𝟙 R := by
  rw [TopCat.negation_singleton_eq_conj, reducedSphereDegreeEndomorphism_comp,
    reducedSphereDegreeEndomorphism_comp, reducedSphereDegreeEndomorphism_negation_zero,
    Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg,
    ← reducedSphereDegreeEndomorphism_comp, TopCat.coordinateSwap_comp_self,
    reducedSphereDegreeEndomorphism_id]

private theorem reducedSphereDegreeEndomorphism_negation (R : AddCommGrpCat.{0}) (n : ℕ)
    (S : Finset (Fin (n + 1))) :
    reducedSphereDegreeEndomorphism R n
        (TopCat.sphereMapOfLinearIsometry n (TopCat.coordinateNegation n S).toLinearIsometry) =
      (-1 : ℤ) ^ S.card • 𝟙 R := by
  induction S using Finset.induction_on with
  | empty =>
    rw [TopCat.negation_empty, reducedSphereDegreeEndomorphism_id, Finset.card_empty, pow_zero,
      one_smul]
  | insert i S hi ih =>
    rw [TopCat.negation_insert n S i hi, reducedSphereDegreeEndomorphism_comp, ih,
      reducedSphereDegreeEndomorphism_coordinateReflection, Finset.card_insert_of_notMem hi,
      pow_succ]
    simp

/-- **The antipodal map has degree $(-1)^{n+1}$.** For every abelian group $R$ and every
$n \ge 0$, the antipodal map $x \mapsto -x$ of $S^n$ induces multiplication by $(-1)^{n+1}$ on
$\tilde H_n(S^n; R) \cong R$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, property (f), p. 134, for integral degree in positive dimensions. -/
theorem reducedSphereDegreeEndomorphism_sphereAntipodalMap (R : AddCommGrpCat.{0}) (n : ℕ) :
    reducedSphereDegreeEndomorphism R n (sphereAntipodalMap.{0} n) = (-1 : ℤ) ^ (n + 1) • 𝟙 R := by
  rw [← TopCat.sphereMapOfLinearIsometry_negation_univ, reducedSphereDegreeEndomorphism_negation,
    Finset.card_univ, Fintype.card_fin]

end AlgebraicTopology
