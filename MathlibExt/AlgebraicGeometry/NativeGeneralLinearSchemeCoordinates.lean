/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Native coordinate scheme of the general linear group

The scheme is literally Spec of the polynomial matrix coordinate ring
with its determinant inverted. Its comparison target is the original
invertible-matrix group on every coefficient algebra, including the zero
algebra. A realization pins multiplication and all point maps on that
actual coordinate scheme; it does not choose another group carrier.

Reference: SGA 3, Expose I, the standard affine general linear group;
Zhu, arXiv:1407.8519v3, Section 1.2.1, p. 9, uses this group scheme.

The group structure is the one by which the coordinate scheme represents
invertible matrices: morphisms over `Spec B` from a scheme `T` to the
coordinate scheme are the invertible matrices over the global sections of
`T`, through the images of the coordinates (`representableBy`). On the
spectrum of each algebra this is the invertible-matrix group of the algebra,
which gives the realization `generalLinearPointRealization`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open AlgebraicGroupPointRepresentations

variable (B : Type) [CommRing B] (n : ℕ)

/-- Every entry of the universal matrix is its actual polynomial coordinate. -/
def universalMatrix : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) B) :=
  fun i j ↦ MvPolynomial.X (i, j)

/-- The actual determinant-localized coordinate ring. -/
abbrev CoordinateRing := Localization.Away (Matrix.det (universalMatrix B n))

/-- The standard general linear scheme over the original coefficient ring. -/
def scheme : Over (Spec (.of B)) :=
  Over.mk (Spec.algebraMap B (CoordinateRing B n))

/-- Native realization on the fixed coordinate scheme and all algebra tests. The matrix of a point
is its ring map evaluated on the localised universal coordinates `X(i,j)`: a natural group
isomorphism alone would not pin the coordinates, since composing with inversion is natural. -/
structure PointRealization where
  [group : GrpObj (scheme B n)]
  points : groups B (scheme B n) ≅ linearGroups B n
  coordinates : ∀ (A : CommAlgCat.{0} B) (g : (testSchemes B).obj (Opposite.op A) ⟶ scheme B n)
    (i j : Fin n),
    ((show GL (Fin n) A from (points.hom.app A).hom g) : Matrix (Fin n) (Fin n) A) i j =
      (Spec.preimage g.left).hom
        (algebraMap (MvPolynomial (Fin n × Fin n) B) (CoordinateRing B n) (MvPolynomial.X (i, j)))

section Sections

variable {X : Scheme.{0}} {R : CommRingCat.{0}}

/-- **The ring map on global sections of a morphism to an affine scheme.** For a scheme $X$, a
commutative ring $R$ and a morphism $g : X \to \operatorname{Spec} R$, the ring map
$R \to \Gamma(X, \mathcal{O}_X)$ obtained from $g$ on global sections, identifying
$\Gamma(\operatorname{Spec} R)$ with $R$. -/
def globalSectionsMap (g : X ⟶ Spec R) : R →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso R).inv ≫ g.appTop).hom

/-- **Global sections of a composite.** For morphisms $f : Y \to X$ and
$g : X \to \operatorname{Spec} R$, the global-sections map of $g \circ f$ is the global-sections
map of $g$ followed by $f^\ast : \Gamma(X) \to \Gamma(Y)$. -/
theorem globalSectionsMap_comp {Y : Scheme.{0}} (f : Y ⟶ X) (g : X ⟶ Spec R) (r : R) :
    globalSectionsMap (f ≫ g) r = f.appTop.hom (globalSectionsMap g r) := by
  simp only [globalSectionsMap, Scheme.Hom.comp_appTop]
  rfl

/-- **Global sections of the morphism defined by a ring map.** For a ring map
$\varphi : R \to \Gamma(X, \mathcal{O}_X)$, the morphism $X \to \operatorname{Spec}
\Gamma(X, \mathcal{O}_X) \to \operatorname{Spec} R$ it defines has global-sections map
$\varphi$. -/
theorem globalSectionsMap_toSpecΓ_comp (φ : R ⟶ Γ(X, ⊤)) :
    globalSectionsMap (X.toSpecΓ ≫ Spec.map φ) = φ.hom := by
  ext r
  simp only [globalSectionsMap, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- **Global sections of a morphism of spectra.** For a ring map $\varphi : R \to A$, the
global-sections map of $\operatorname{Spec} \varphi$ sends $r$ to $\varphi(r)$, read in
$\Gamma(\operatorname{Spec} A)$. -/
theorem globalSectionsMap_specMap {A : CommRingCat.{0}} (φ : R ⟶ A) (r : R) :
    globalSectionsMap (Spec.map φ) r = (Scheme.ΓSpecIso A).inv (φ r) := by
  simp only [globalSectionsMap]
  rw [← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- **Global sections of a composite with a morphism of spectra.** For
$g : X \to \operatorname{Spec} A$ and a ring map $\varphi : R \to A$, the global-sections map of
$\operatorname{Spec}(\varphi) \circ g$ sends $r$ to the global-sections map of $g$ at
$\varphi(r)$. -/
theorem globalSectionsMap_comp_specMap {A : CommRingCat.{0}} (g : X ⟶ Spec A) (φ : R ⟶ A)
    (r : R) : globalSectionsMap (g ≫ Spec.map φ) r = globalSectionsMap g (φ r) := by
  simp only [globalSectionsMap, Scheme.Hom.comp_appTop]
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

end Sections

/-- **The structure ring map of a scheme over $\operatorname{Spec} B$.** For a scheme $T$ over
$\operatorname{Spec} B$, the ring map $B \to \Gamma(T, \mathcal{O}_T)$ given by its structure
morphism. -/
def structureHom (T : Over (Spec (.of B))) : B →+* Γ(T.left, ⊤) :=
  globalSectionsMap T.hom

/-- **The functor of points $T \mapsto \mathrm{GL}_n(\Gamma(T, \mathcal{O}_T))$.** For a
commutative ring $B$ and $n \in \mathbb{N}$, the presheaf of groups on schemes over
$\operatorname{Spec} B$ sending $T$ to the group of invertible $n \times n$ matrices over
$\Gamma(T, \mathcal{O}_T)$, with pull-back of entries along morphisms. -/
def globalLinearGroups : (Over (Spec (.of B)))ᵒᵖ ⥤ GrpCat where
  obj T := GrpCat.of (GL (Fin n) Γ(T.unop.left, ⊤))
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map f.unop.left.appTop.hom)
  map_id T := by
    ext g i j
    simp
  map_comp f g := by
    ext x i j
    simp
    rfl

variable {B n}

/-- **Points of the coordinate scheme respect the base.** For a morphism $g$ over
$\operatorname{Spec} B$ from $T$ to the general linear scheme, the global-sections map of $g$
restricted to $B$ is the structure ring map of $T$. -/
theorem structureHom_eq {T : Over (Spec (.of B))} (g : T ⟶ scheme B n) :
    (globalSectionsMap g.left).comp (algebraMap B (CoordinateRing B n)) = structureHom B T := by
  ext b
  have h : g.left ≫ Spec.map (CommRingCat.ofHom (algebraMap B (CoordinateRing B n))) =
      T.hom := Over.w g
  change globalSectionsMap g.left (algebraMap B (CoordinateRing B n) b) =
    globalSectionsMap T.hom b
  rw [← h]
  exact (globalSectionsMap_comp_specMap (R := CommRingCat.of B) g.left
    (CommRingCat.ofHom (algebraMap B (CoordinateRing B n))) b).symm

/-- **The matrix of a point of the general linear scheme.** For a morphism $g$ over
$\operatorname{Spec} B$ from $T$ to the general linear scheme, the $n \times n$ matrix over
$\Gamma(T, \mathcal{O}_T)$ whose $(i, j)$ entry is the image of the coordinate $X_{ij}$. -/
def pointMatrix {T : Over (Spec (.of B))} (g : T ⟶ scheme B n) :
    Matrix (Fin n) (Fin n) Γ(T.left, ⊤) :=
  fun i j ↦ globalSectionsMap g.left
    (algebraMap (MvPolynomial (Fin n × Fin n) B) (CoordinateRing B n) (MvPolynomial.X (i, j)))

/-- **The matrix of a point is invertible.** The determinant of the matrix of a point of the
general linear scheme is a unit, as the image of the inverted determinant. -/
theorem isUnit_det_pointMatrix {T : Over (Spec (.of B))} (g : T ⟶ scheme B n) :
    IsUnit (pointMatrix g).det := by
  have h : (pointMatrix g) = ((globalSectionsMap g.left).comp
      (algebraMap (MvPolynomial (Fin n × Fin n) B) (CoordinateRing B n))).mapMatrix
        (universalMatrix B n) := by
    ext i j
    rfl
  rw [h, ← RingHom.map_det]
  exact (IsLocalization.Away.algebraMap_isUnit (S := CoordinateRing B n)
    (universalMatrix B n).det).map (globalSectionsMap g.left)

/-- **The invertible matrix of a point of the general linear scheme.** The matrix of a point $g$,
as an element of $\mathrm{GL}_n(\Gamma(T, \mathcal{O}_T))$. -/
def pointGL {T : Over (Spec (.of B))} (g : T ⟶ scheme B n) : GL (Fin n) Γ(T.left, ⊤) :=
  Matrix.GeneralLinearGroup.mk'' (pointMatrix g) (isUnit_det_pointMatrix g)

/-- **Evaluation of polynomials at the entries of an invertible matrix.** For a scheme $T$ over
$\operatorname{Spec} B$ and $M \in \mathrm{GL}_n(\Gamma(T, \mathcal{O}_T))$, the ring map
$B[X_{ij}] \to \Gamma(T, \mathcal{O}_T)$ that is the structure map on $B$ and sends $X_{ij}$
to $M_{ij}$. -/
def evalHom (T : Over (Spec (.of B))) (M : GL (Fin n) Γ(T.left, ⊤)) :
    MvPolynomial (Fin n × Fin n) B →+* Γ(T.left, ⊤) :=
  MvPolynomial.eval₂Hom (structureHom B T) (fun ij ↦ (M : Matrix _ _ _) ij.1 ij.2)

/-- **The determinant evaluates to a unit.** Evaluating the universal determinant at the
entries of an invertible matrix gives a unit. -/
theorem isUnit_evalHom_det (T : Over (Spec (.of B))) (M : GL (Fin n) Γ(T.left, ⊤)) :
    IsUnit (evalHom T M (universalMatrix B n).det) := by
  rw [RingHom.map_det]
  have : (evalHom T M).mapMatrix (universalMatrix B n) = (M : Matrix _ _ _) := by
    ext i j
    simp [evalHom, universalMatrix]
  rw [this]
  exact Matrix.isUnits_det_units M

/-- **The ring map from the coordinate ring defined by an invertible matrix.** For
$M \in \mathrm{GL}_n(\Gamma(T, \mathcal{O}_T))$, the ring map
$B[X_{ij}][\det^{-1}] \to \Gamma(T, \mathcal{O}_T)$ sending $X_{ij}$ to $M_{ij}$. -/
def coordinateHom (T : Over (Spec (.of B))) (M : GL (Fin n) Γ(T.left, ⊤)) :
    CoordinateRing B n →+* Γ(T.left, ⊤) :=
  IsLocalization.Away.lift _ (isUnit_evalHom_det T M)

/-- **The ring map of an invertible matrix on polynomials.** On the image of a polynomial,
the ring map defined by $M$ is evaluation at the entries of $M$. -/
theorem coordinateHom_algebraMap (T : Over (Spec (.of B))) (M : GL (Fin n) Γ(T.left, ⊤))
    (p : MvPolynomial (Fin n × Fin n) B) :
    coordinateHom T M (algebraMap _ (CoordinateRing B n) p) = evalHom T M p :=
  IsLocalization.Away.lift_eq _ _ p

/-- **The ring map of an invertible matrix respects the base.** Restricted to $B$, the ring map
defined by $M$ is the structure ring map of $T$. -/
theorem coordinateHom_comp_algebraMap (T : Over (Spec (.of B))) (M : GL (Fin n) Γ(T.left, ⊤)) :
    (coordinateHom T M).comp (algebraMap B (CoordinateRing B n)) = structureHom B T := by
  ext b
  rw [IsScalarTower.algebraMap_eq B (MvPolynomial (Fin n × Fin n) B) (CoordinateRing B n)]
  simp [coordinateHom_algebraMap, evalHom]

/-- **The structure morphism through global sections.** For a scheme $T$ over
$\operatorname{Spec} B$, the canonical morphism $T \to \operatorname{Spec} \Gamma(T)$ followed by
$\operatorname{Spec}$ of the structure ring map is the structure morphism. -/
theorem toSpecΓ_comp_structureHom (T : Over (Spec (.of B))) :
    T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (structureHom B T)) = T.hom := by
  apply ext_to_Spec
  apply CommRingCat.hom_ext
  exact globalSectionsMap_toSpecΓ_comp _

/-- **The point of the general linear scheme defined by an invertible matrix.** For a scheme $T$
over $\operatorname{Spec} B$ and $M \in \mathrm{GL}_n(\Gamma(T, \mathcal{O}_T))$, the morphism
over $\operatorname{Spec} B$ from $T$ to the general linear scheme whose coordinates are the
entries of $M$. -/
def homOfGL (T : Over (Spec (.of B))) (M : GL (Fin n) Γ(T.left, ⊤)) : T ⟶ scheme B n :=
  Over.homMk (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (coordinateHom T M))) (by
    change (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (coordinateHom T M))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B (CoordinateRing B n))) = T.hom
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      coordinateHom_comp_algebraMap, toSpecΓ_comp_structureHom])

/-- **The ring map of the matrix of a point.** The ring map defined by the matrix of a point
$g$ is the global-sections map of $g$. -/
theorem coordinateHom_pointGL {T : Over (Spec (.of B))} (g : T ⟶ scheme B n) :
    coordinateHom T (pointGL g) = globalSectionsMap g.left := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (universalMatrix B n).det)
  apply MvPolynomial.ringHom_ext
  · intro b
    simp only [RingHom.comp_apply, coordinateHom_algebraMap]
    simp only [evalHom, MvPolynomial.eval₂Hom_C]
    rw [← structureHom_eq g, RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
  · intro ij
    simp only [RingHom.comp_apply, coordinateHom_algebraMap]
    simp [evalHom, pointGL, pointMatrix]

/-- **The general linear scheme represents invertible matrices.** For every scheme $T$ over
$\operatorname{Spec} B$, morphisms over $\operatorname{Spec} B$ from $T$ to
$\operatorname{Spec} B[X_{ij}][\det^{-1}]$ correspond to invertible $n \times n$ matrices over
$\Gamma(T, \mathcal{O}_T)$, by taking the images of the coordinates $X_{ij}$, naturally in $T$.
-/
def representableBy :
    (globalLinearGroups B n ⋙ forget GrpCat).RepresentableBy (scheme B n) where
  homEquiv {T} :=
    { toFun := fun g ↦ pointGL g
      invFun := fun M ↦ homOfGL T M
      left_inv := fun g ↦ by
        apply Over.OverMorphism.ext
        apply ext_to_Spec
        apply CommRingCat.hom_ext
        change globalSectionsMap (T.left.toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (coordinateHom T (pointGL g)))) = globalSectionsMap g.left
        rw [globalSectionsMap_toSpecΓ_comp]
        exact coordinateHom_pointGL g
      right_inv := fun M ↦ by
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        change globalSectionsMap (T.left.toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (coordinateHom T M))) _ = _
        rw [globalSectionsMap_toSpecΓ_comp]
        exact (coordinateHom_algebraMap T M _).trans (by simp [evalHom]) }
  homEquiv_comp {T T'} f g := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change globalSectionsMap (f.left ≫ g.left) _ = f.left.appTop.hom (globalSectionsMap g.left _)
    exact globalSectionsMap_comp _ _ _

/-- **Invertible matrices over the global sections of a spectrum.** For a $B$-algebra $A$, the
identification $\Gamma(\operatorname{Spec} A) \cong A$ gives a group isomorphism
$\mathrm{GL}_n(\Gamma(\operatorname{Spec} A)) \cong \mathrm{GL}_n(A)$. -/
def specGLEquiv (A : CommAlgCat.{0} B) :
    GL (Fin n) Γ(Spec (CommRingCat.of A), ⊤) ≃* GL (Fin n) A where
  toFun := Matrix.GeneralLinearGroup.map
    (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.toRingHom
  invFun := Matrix.GeneralLinearGroup.map
    (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.symm.toRingHom
  left_inv M := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    simp [Matrix.GeneralLinearGroup.map_apply]
  right_inv M := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    simp [Matrix.GeneralLinearGroup.map_apply]
  map_mul' M N := map_mul _ M N

/-- **Naturality of the identification on spectra.** The isomorphisms
$\mathrm{GL}_n(\Gamma(\operatorname{Spec} A)) \cong \mathrm{GL}_n(A)$ commute with the maps
induced by a morphism of $B$-algebras $A \to A'$. -/
theorem specGLEquiv_naturality {A A' : CommAlgCat.{0} B} (f : A ⟶ A')
    (M : GL (Fin n) Γ(Spec (CommRingCat.of A), ⊤)) :
    specGLEquiv A' (Matrix.GeneralLinearGroup.map
      (Spec.map (CommRingCat.ofHom f.hom.toRingHom)).appTop.hom M) =
      Matrix.GeneralLinearGroup.map f.hom.toRingHom (specGLEquiv A M) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have h := congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.hom.toRingHom)).hom
    ((M : Matrix _ _ _) i j))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  simp only [specGLEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.GeneralLinearGroup.map_apply]
  exact h

variable (B n) in
/-- **The functor of points on spectra of algebras.** Restricted to spectra of $B$-algebras, the
presheaf $T \mapsto \mathrm{GL}_n(\Gamma(T, \mathcal{O}_T))$ is the functor
$A \mapsto \mathrm{GL}_n(A)$. -/
def specGLIso : (testSchemes B).rightOp ⋙ globalLinearGroups B n ≅ linearGroups B n :=
  NatIso.ofComponents (fun A ↦ (specGLEquiv A).toGrpIso) (by
    intro A A' f
    ext M
    exact specGLEquiv_naturality f M)

/-- **Global sections of a morphism of spectra, read in the ring.** For a ring map
$\varphi : R \to A$, the global-sections map of $\operatorname{Spec} \varphi$, followed by the
identification $\Gamma(\operatorname{Spec} A) \cong A$, sends $r$ to $\varphi(r)$. -/
theorem ΓSpecIso_hom_globalSectionsMap_specMap {A : CommRingCat.{0}} {R : CommRingCat.{0}}
    (φ : R ⟶ A) (r : R) :
    (Scheme.ΓSpecIso A).hom (globalSectionsMap (Spec.map φ) r) = φ r := by
  rw [globalSectionsMap_specMap]
  exact Iso.inv_hom_id_apply _ _

end MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates

namespace WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations
open MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates

/-- Realize the fixed determinant-localized coordinate scheme on every algebra. -/
def generalLinearPointRealization (B : Type) [CommRing B] (n : ℕ) : PointRealization B n where
  group := GrpObj.ofRepresentableBy (scheme B n) (globalLinearGroups B n) representableBy
  points := Functor.isoWhiskerLeft (testSchemes B).rightOp
      (yonedaGrpObjIsoOfRepresentableBy (scheme B n) (globalLinearGroups B n)
        representableBy) ≪≫ specGLIso B n
  coordinates A g i j := by
    have key := ΓSpecIso_hom_globalSectionsMap_specMap (Spec.preimage g.left)
      (algebraMap (MvPolynomial (Fin n × Fin n) B) (CoordinateRing B n) (MvPolynomial.X (i, j)))
    have hg := Spec.map_preimage g.left
    exact (congrArg (fun f ↦ (Scheme.ΓSpecIso _).hom (globalSectionsMap f
      (algebraMap (MvPolynomial (Fin n × Fin n) B) (CoordinateRing B n)
        (MvPolynomial.X (i, j))))) hg.symm).trans key

end WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry
