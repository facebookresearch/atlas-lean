/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupTorsorGeometry
public import MathlibExt.AlgebraicGeometry.GeneralStackGeometry
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The actual affine quotient sources for filtrations and modifications

The multiplicative group is Spec of the native Laurent-polynomial Hopf
algebra. The affine line and nodal surface have their literal coordinate
rings. An action comparison is fixed on every scheme-valued point and
coordinate; these equations determine the entire action by Yoneda.

The punctured surface removes the closed origin, by D(s) ∪ D(t), rather
than removing the closed point of the trait. No lifting criterion or
good-moduli-space existence is built into these source definitions.

References: Alper–Halpern-Leistner–Heinloth, arXiv:1812.01128v5,
§2.3 and §3.5, equation (3.6), Definitions 3.36 and 3.38.
Native group and quotient-family operations are existing Mathlib and
GroupTorsorGeometry operations; this file fixes their coordinates.

Both normalized actions are constructed here, over every base ring, as
`contractingAction` and `oppositeWeightAction`: each is `Spec` of its
coaction, and its action laws are checked on coordinates, since a morphism
to an affine scheme is determined by its coordinates.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ThetaQuotientSources

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj Opposite
open _root_.AlgebraicGeometry
open GroupTorsorGeometry
open _root_.AlgebraicGeometry.GeneralStackGeometry

universe u
variable (R : Type u) [CommRing R]

/-- The actual multiplicative group, with its native Laurent Hopf structure. -/
abbrev multiplicativeGroup : Over (Spec (.of R)) :=
  (Spec (.of (LaurentPolynomial R))).asOver (Spec (.of R))

/-- The literal affine line over the trait. -/
abbrev affineLine : Over (Spec (.of R)) :=
  (Spec (.of (Polynomial R))).asOver (Spec (.of R))

open scoped TensorProduct

/-- The fixed coaction sends X to T ⊗ X. -/
def contractingCoaction : Polynomial R →ₐ[R] LaurentPolynomial R ⊗[R] Polynomial R :=
  Polynomial.aeval ((LaurentPolynomial.T 1) ⊗ₜ[R] Polynomial.X)

/-- The source scheme action is Spec of that actual coaction. -/
def contractingMap : ((multiplicativeGroup R) ⊗ affineLine R).left ⟶ (affineLine R).left :=
  (pullbackSpecIso R (LaurentPolynomial R) (Polynomial R)).hom ≫
    Spec.map (CommRingCat.ofHom (contractingCoaction R).toRingHom)

/-- Pullback of an affine coordinate through the native global-section isomorphism. -/
def coordinate {B : Type u} [CommRing B] {T : Scheme.{u}}
    (f : T ⟶ Spec (.of B)) (b : B) : Γ(T, ⊤) :=
  (((Scheme.ΓSpecIso (.of B)).inv ≫ f.appTop).hom) b

/-- The contracting weight-one action is normalized on all scheme tests. -/
class ContractingAction where
  [action : ModObj (multiplicativeGroup R) (affineLine R)]
  map_normalized : γ[multiplicativeGroup R,affineLine R].left = contractingMap R
  normalized : ∀ (T : Scheme.{u})
    (g : T ⟶ (multiplicativeGroup R).left) (x : T ⟶ (affineLine R).left)
    (h : g ≫ (multiplicativeGroup R).hom = x ≫ (affineLine R).hom),
    coordinate (pullback.lift g x h ≫ γ[multiplicativeGroup R,affineLine R].left)
      Polynomial.X =
      coordinate g (LaurentPolynomial.T 1) * coordinate x Polynomial.X

attribute [instance_reducible] ContractingAction.action
attribute [instance] ContractingAction.action

/-- Actual Θ-valued points: torsors and equivariant maps to the affine line. -/
abbrev ThetaObject (A : ContractingAction R) (T : Over (Spec (.of R))) :=
  let _ := A.action
  QuotientObject (multiplicativeGroup R) (affineLine R) T

/-- The fixed coordinate ring R[s,t]/(st-π). -/
def nodeIdeal (π : R) : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C π}

abbrev NodeRing (π : R) := MvPolynomial (Fin 2) R ⧸ nodeIdeal R π

def nodeS (π : R) : NodeRing R π :=
  Ideal.Quotient.mk (nodeIdeal R π) (MvPolynomial.X 0)

def nodeT (π : R) : NodeRing R π :=
  Ideal.Quotient.mk (nodeIdeal R π) (MvPolynomial.X 1)

/-- The actual affine surface, including nilpotents in R. -/
abbrev nodeSurface (π : R) : Over (Spec (.of R)) :=
  (Spec (.of (NodeRing R π))).asOver (Spec (.of R))

/-- The two weights are fixed to +1 and -1 on the actual surface coordinates. -/
class OppositeWeightAction (π : R) where
  [action : ModObj (multiplicativeGroup R) (nodeSurface R π)]
  coaction : NodeRing R π →ₐ[R] LaurentPolynomial R ⊗[R] NodeRing R π
  coaction_s : coaction (nodeS R π) = (LaurentPolynomial.T 1) ⊗ₜ[R] nodeS R π
  coaction_t : coaction (nodeT R π) = (LaurentPolynomial.T (-1)) ⊗ₜ[R] nodeT R π
  map_normalized : γ[multiplicativeGroup R,nodeSurface R π].left =
    (pullbackSpecIso R (LaurentPolynomial R) (NodeRing R π)).hom ≫
      Spec.map (CommRingCat.ofHom coaction.toRingHom)
  normalized_s : ∀ (T : Scheme.{u})
    (g : T ⟶ (multiplicativeGroup R).left) (x : T ⟶ (nodeSurface R π).left)
    (h : g ≫ (multiplicativeGroup R).hom = x ≫ (nodeSurface R π).hom),
    coordinate (pullback.lift g x h ≫ γ[multiplicativeGroup R,nodeSurface R π].left)
      (nodeS R π) = coordinate g (LaurentPolynomial.T 1) * coordinate x (nodeS R π)
  normalized_t : ∀ (T : Scheme.{u})
    (g : T ⟶ (multiplicativeGroup R).left) (x : T ⟶ (nodeSurface R π).left)
    (h : g ≫ (multiplicativeGroup R).hom = x ≫ (nodeSurface R π).hom),
    coordinate (pullback.lift g x h ≫ γ[multiplicativeGroup R,nodeSurface R π].left)
      (nodeT R π) = coordinate g (LaurentPolynomial.T (-1)) * coordinate x (nodeT R π)

attribute [instance_reducible] OppositeWeightAction.action
attribute [instance] OppositeWeightAction.action

abbrev SurfaceObject {π : R} (A : OppositeWeightAction R π)
    (T : Over (Spec (.of R))) :=
  let _ := A.action
  QuotientObject (multiplicativeGroup R) (nodeSurface R π) T

def sOpen (π : R) : (nodeSurface R π).left.Opens :=
  (nodeSurface R π).left.basicOpen ((Scheme.ΓSpecIso (.of (NodeRing R π))).inv.hom (nodeS R π))

def tOpen (π : R) : (nodeSurface R π).left.Opens :=
  (nodeSurface R π).left.basicOpen ((Scheme.ΓSpecIso (.of (NodeRing R π))).inv.hom (nodeT R π))

/-- Removing the origin is exactly D(s) ∪ D(t). -/
def puncturedSurface (π : R) : (nodeSurface R π).left.Opens := sOpen R π ⊔ tOpen R π

/-- The trait's Θ puncture removes the closed origin, by D(π) ∪ D(X). -/
def thetaPuncture (π : R) : (affineLine R).left.Opens :=
  (affineLine R).left.basicOpen
      ((Scheme.ΓSpecIso (.of (Polynomial R))).inv.hom (Polynomial.C π)) ⊔
    (affineLine R).left.basicOpen
      ((Scheme.ΓSpecIso (.of (Polynomial R))).inv.hom Polynomial.X)

/-- A presentation of a stack over $\operatorname{Spec} R$ as the quotient stack $[W/G]$, for a
group scheme $G$ over $R$ acting on an $R$-scheme $W$: a stack over $\operatorname{Spec} R$; for
every $R$-scheme $T$, an equivalence between its fibre groupoid over $T$ and the groupoid of fppf
$G$-torsors over $T$ with $G$-equivariant maps to $W$ (`QuotientObject`); and, for every morphism
$f : V \to T$ and every object $x$ over $T$, a pullback of the torsor of $x$ along $f$, identified
with the fibre product (`Reindex`), and an isomorphism from the image of the restriction of $x$
along $f$ to the resulting quotient object over $V$. These isomorphisms are natural in $x$, for
every arrow of the fibre, and compatible with the identity and composition isomorphisms of the
stack. -/
structure QuotientSource {G W : Over (Spec (.of R))} [GrpObj G] [ModObj G W] where
  stack : RelativeStack (Spec (.of R))
  fibre : ∀ T : Over (Spec (.of R)), stack.Fibre T ≌ QuotientObject G W T
  reindex : ∀ {T V : Over (Spec (.of R))} (f : V ⟶ T)
    (x : stack.Fibre T), Reindex G ((fibre T).functor.obj x).torsor f
  restriction : ∀ {T V : Over (Spec (.of R))} (f : V ⟶ T)
    (x : stack.Fibre T),
    QuotientIso G W
      ((fibre V).functor.obj ((stack.toPseudofunctor.map f.op.toLoc).toFunctor.obj x))
      (reindexObject G W ((fibre T).functor.obj x) f (reindex f x))
  arrow_naturality : ∀ {T V : Over (Spec (.of R))} (f : V ⟶ T)
    {x y : stack.Fibre T} (a : x ⟶ y),
    (((fibre V).functor.map ((stack.toPseudofunctor.map f.op.toLoc).toFunctor.map a)).iso.hom ≫
      (restriction f y).iso.hom ≫ (reindex f y).original G) =
      (restriction f x).iso.hom ≫ (reindex f x).original G ≫
        ((fibre T).functor.map a).iso.hom
  identity_normalized : ∀ (T : Over (Spec (.of R))) (x : stack.Fibre T),
    (restriction (𝟙 T) x).iso.hom ≫ (reindex (𝟙 T) x).original G =
      ((fibre T).functor.map
        ((Cat.Hom.toNatIso (stack.toPseudofunctor.mapId (.mk (op T)))).hom.app x)).iso.hom
  composition_normalized : ∀ {T V U : Over (Spec (.of R))}
    (f : V ⟶ T) (g : U ⟶ V) (x : stack.Fibre T),
    (restriction (g ≫ f) x).iso.hom ≫ (reindex (g ≫ f) x).original G =
      ((fibre U).functor.map
        ((Cat.Hom.toNatIso
          (stack.toPseudofunctor.mapComp f.op.toLoc g.op.toLoc)).hom.app x)).iso.hom ≫
      (restriction g ((stack.toPseudofunctor.map f.op.toLoc).toFunctor.obj x)).iso.hom ≫
      (reindex g ((stack.toPseudofunctor.map f.op.toLoc).toFunctor.obj x)).original G ≫
      (restriction f x).iso.hom ≫ (reindex f x).original G


section Coordinates

variable {T : Scheme.{u}}

/-- **Coordinates are multiplicative.** For a morphism of schemes $f : T \to \operatorname{Spec} B$
and elements $a, b \in B$, the coordinate of $f$ at $ab$ is the product of the coordinates of $f$
at $a$ and at $b$. -/
theorem coordinate_mul {B : Type u} [CommRing B] (f : T ⟶ Spec (.of B)) (a b : B) :
    coordinate f (a * b) = coordinate f a * coordinate f b :=
  map_mul _ a b

/-- **The coordinate at one.** For a morphism of schemes $f : T \to \operatorname{Spec} B$, the
coordinate of $f$ at $1 \in B$ is $1$. -/
theorem coordinate_one {B : Type u} [CommRing B] (f : T ⟶ Spec (.of B)) :
    coordinate f 1 = 1 :=
  map_one _

/-- **Coordinates of a composite with `Spec.map`.** For a ring homomorphism $\varphi : B \to C$, a
morphism of schemes $f : T \to \operatorname{Spec} C$ and $b \in B$, the coordinate of
$\operatorname{Spec}(\varphi) \circ f : T \to \operatorname{Spec} B$ at $b$ is the coordinate of
$f$ at $\varphi(b)$. -/
theorem coordinate_comp_specMap {B C : Type u} [CommRing B] [CommRing C]
    (f : T ⟶ Spec (.of C)) (φ : B →+* C) (b : B) :
    coordinate (f ≫ Spec.map (CommRingCat.ofHom φ)) b = coordinate f (φ b) := by
  simp only [coordinate, Scheme.Hom.comp_appTop]
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- **Morphisms to an affine scheme are determined by their coordinates.** Two morphisms of
schemes $f, g : T \to \operatorname{Spec} B$ whose coordinates agree at every $b \in B$ are
equal. -/
theorem hom_ext_of_coordinate {B : Type u} [CommRing B] {f g : T ⟶ Spec (.of B)}
    (h : ∀ b, coordinate f b = coordinate g b) : f = g := by
  apply ext_of_isAffine
  have : (Scheme.ΓSpecIso (.of B)).inv ≫ f.appTop = (Scheme.ΓSpecIso (.of B)).inv ≫ g.appTop := by
    ext b
    exact h b
  simpa using this

/-- **Coordinates on a fibre product of spectra.** Let $S$ and $S'$ be $R$-algebras and let
$\varphi : T \to \operatorname{Spec} S \times_{\operatorname{Spec} R} \operatorname{Spec} S'$ be a
morphism of schemes. Composed with the canonical isomorphism onto
$\operatorname{Spec}(S \otimes_R S')$, $\varphi$ has coordinate at $s \otimes t$ equal to the
product of the coordinate of its first component at $s$ and the coordinate of its second component
at $t$. -/
theorem coordinate_pullbackSpecIso_tmul {S S' : Type u} [CommRing S] [CommRing S']
    [Algebra R S] [Algebra R S']
    (φ : T ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S'))))
    (s : S) (t : S') :
    coordinate (φ ≫ (pullbackSpecIso R S S').hom) (s ⊗ₜ[R] t) =
      coordinate (φ ≫ pullback.fst _ _) s * coordinate (φ ≫ pullback.snd _ _) t := by
  have hst : s ⊗ₜ[R] t =
      (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] S') s *
        ((Algebra.TensorProduct.includeRight : S' →ₐ[R] S ⊗[R] S') : S' →+* S ⊗[R] S') t := by
    simp
  rw [hst, coordinate_mul, ← coordinate_comp_specMap, ← coordinate_comp_specMap,
    Category.assoc, Category.assoc, pullbackSpecIso_hom_fst, pullbackSpecIso_hom_snd]

end Coordinates

section Contracting

/-- **Morphisms to the affine line are determined by the coordinate $X$.** Two morphisms over
$\operatorname{Spec} R$ from an $R$-scheme $Y$ to the affine line
$\mathbb{A}^1_R = \operatorname{Spec} R[X]$ with the same coordinate $X$ are equal. -/
theorem affineLine_hom_ext {Y : Over (Spec (.of R))} {f g : Y ⟶ affineLine R}
    (h : coordinate f.left Polynomial.X = coordinate g.left Polynomial.X) : f = g := by
  ext1
  apply hom_ext_of_coordinate
  have hC : ∀ (k : Y ⟶ affineLine R) (r : R),
      coordinate k.left (Polynomial.C r) = coordinate Y.hom r := by
    intro k r
    rw [← Over.w k]
    exact (coordinate_comp_specMap k.left (algebraMap R (Polynomial R)) r).symm
  let F : Polynomial R →+* Γ(Y.left, ⊤) :=
    ((Scheme.ΓSpecIso (.of (Polynomial R))).inv ≫ f.left.appTop).hom
  let G : Polynomial R →+* Γ(Y.left, ⊤) :=
    ((Scheme.ΓSpecIso (.of (Polynomial R))).inv ≫ g.left.appTop).hom
  have hFG : F = G := by
    apply Polynomial.ringHom_ext
    · intro r
      exact (hC f r).trans (hC g r).symm
    · exact h
  intro b
  exact congr($hFG b)

/-- **The contracting map on coordinates.** For a morphism of schemes
$\varphi : W \to \mathbb{G}_{m,R} \times_R \mathbb{A}^1_R$, the coordinate $X$ of $\varphi$ followed
by the contracting map is the coordinate $T$ of the first component of $\varphi$ times the
coordinate $X$ of its second component. -/
theorem coordinate_comp_contractingMap {W : Scheme.{u}}
    (φ : W ⟶ ((multiplicativeGroup R) ⊗ affineLine R).left) :
    coordinate (φ ≫ contractingMap R) Polynomial.X =
      coordinate (φ ≫ pullback.fst _ _) (LaurentPolynomial.T 1) *
        coordinate (φ ≫ pullback.snd _ _) Polynomial.X := by
  have hX : (contractingCoaction R).toRingHom Polynomial.X =
      (LaurentPolynomial.T 1) ⊗ₜ[R] Polynomial.X := by
    simp [contractingCoaction]
  have h2 := coordinate_comp_specMap
    (φ ≫ (pullbackSpecIso R (LaurentPolynomial R) (Polynomial R)).hom)
    (contractingCoaction R).toRingHom Polynomial.X
  rw [hX] at h2
  exact (congrArg (fun f => coordinate f Polynomial.X) (Category.assoc _ _ _).symm).trans
    (h2.trans (coordinate_pullbackSpecIso_tmul R φ _ _))

/-- **The contracting map lies over $\operatorname{Spec} R$.** The contracting map
$\mathbb{G}_{m,R} \times_R \mathbb{A}^1_R \to \mathbb{A}^1_R$ followed by the structure morphism of
$\mathbb{A}^1_R$ is the structure morphism of $\mathbb{G}_{m,R} \times_R \mathbb{A}^1_R$. -/
theorem contractingMap_comp_hom :
    contractingMap R ≫ (affineLine R).hom = ((multiplicativeGroup R) ⊗ affineLine R).hom := by
  have hc : ((contractingCoaction R).toRingHom.comp (algebraMap R (Polynomial R))) =
      algebraMap R (LaurentPolynomial R ⊗[R] Polynomial R) :=
    (contractingCoaction R).comp_algebraMap
  have key : (pullbackSpecIso R (LaurentPolynomial R) (Polynomial R)).hom ≫
      Spec.map (CommRingCat.ofHom (contractingCoaction R).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) =
      pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc]
    exact pullbackSpecIso_hom_base R _ _
  exact (Category.assoc _ _ _).trans key

/-- **The contracting map over $\operatorname{Spec} R$.** The contracting map
$\mathbb{G}_{m,R} \times_R \mathbb{A}^1_R \to \mathbb{A}^1_R$, $(t, x) \mapsto tx$, which is
$\operatorname{Spec}$ of the coaction $X \mapsto T \otimes X$, as a morphism of $R$-schemes. -/
def contractingSmul : (multiplicativeGroup R) ⊗ affineLine R ⟶ affineLine R :=
  Over.homMk (contractingMap R) (contractingMap_comp_hom R)

/-- The coordinate `X` of a point of the affine line. -/
private def lineCoord {Y : Over (Spec (.of R))} (f : Y ⟶ affineLine R) : Γ(Y.left, ⊤) :=
  coordinate f.left Polynomial.X

/-- The coordinate `T ^ n` of a point of the multiplicative group. -/
private def unitCoord (n : ℤ) {Y : Over (Spec (.of R))} (f : Y ⟶ multiplicativeGroup R) :
    Γ(Y.left, ⊤) :=
  coordinate f.left (LaurentPolynomial.T n)

private theorem lineCoord_comp_contractingSmul {Y : Over (Spec (.of R))}
    (φ : Y ⟶ (multiplicativeGroup R) ⊗ affineLine R) :
    lineCoord R (φ ≫ contractingSmul R) =
      unitCoord R 1 (φ ≫ fst _ _) * lineCoord R (φ ≫ snd _ _) :=
  coordinate_comp_contractingMap R φ.left

private theorem unitCoord_comp_one (n : ℤ) {Y : Over (Spec (.of R))} (φ : Y ⟶ 𝟙_ _) :
    unitCoord R n (φ ≫ η[multiplicativeGroup R]) = 1 := by
  refine (coordinate_comp_specMap (B := LaurentPolynomial R) (C := R) φ.left
    (Bialgebra.counitAlgHom R (LaurentPolynomial R) : LaurentPolynomial R →+* R)
    (LaurentPolynomial.T n)).trans ?_
  simp [coordinate_one]

private theorem unitCoord_comp_mul (n : ℤ) {Y : Over (Spec (.of R))}
    (φ : Y ⟶ (multiplicativeGroup R) ⊗ multiplicativeGroup R) :
    unitCoord R n (φ ≫ μ[multiplicativeGroup R]) =
      unitCoord R n (φ ≫ fst _ _) * unitCoord R n (φ ≫ snd _ _) := by
  have h2 := coordinate_comp_specMap
    (φ.left ≫ (pullbackSpecIso R (LaurentPolynomial R) (LaurentPolynomial R)).hom)
    (Bialgebra.comulAlgHom R (LaurentPolynomial R) : LaurentPolynomial R →+*
      LaurentPolynomial R ⊗[R] LaurentPolynomial R) (LaurentPolynomial.T n)
  have hT : (Bialgebra.comulAlgHom R (LaurentPolynomial R) : LaurentPolynomial R →+*
      LaurentPolynomial R ⊗[R] LaurentPolynomial R) (LaurentPolynomial.T n) =
      LaurentPolynomial.T n ⊗ₜ[R] LaurentPolynomial.T n := by
    simp
  rw [hT] at h2
  exact (congrArg (fun f => coordinate f (LaurentPolynomial.T n))
    (Category.assoc _ _ _).symm).trans (h2.trans (coordinate_pullbackSpecIso_tmul R φ.left _ _))

private theorem lineCoord_ext {Y : Over (Spec (.of R))} {f g : Y ⟶ affineLine R}
    (h : lineCoord R f = lineCoord R g) : f = g :=
  affineLine_hom_ext R h

/-- **The contracting action of $\mathbb{G}_m$ on $\mathbb{A}^1$.** The contracting map
$(t, x) \mapsto tx$ is an action of the group scheme $\mathbb{G}_{m,R}$ on the affine line
$\mathbb{A}^1_R$, as a module object over $\operatorname{Spec} R$: the unit acts trivially and
the action is compatible with the multiplication of $\mathbb{G}_{m,R}$. -/
@[instance_reducible]
def contractingModObj : ModObj (multiplicativeGroup R) (affineLine R) where
  smul := contractingSmul R
  one_smul := by
    change η ▷ affineLine R ≫ contractingSmul R = (λ_ (affineLine R)).hom
    apply lineCoord_ext
    rw [lineCoord_comp_contractingSmul, whiskerRight_fst, whiskerRight_snd,
      unitCoord_comp_one R 1, _root_.one_mul, CartesianMonoidalCategory.leftUnitor_hom]
  mul_smul := by
    change μ ▷ affineLine R ≫ contractingSmul R =
      (α_ _ _ (affineLine R)).hom ≫ multiplicativeGroup R ◁ contractingSmul R ≫ contractingSmul R
    apply lineCoord_ext
    rw [lineCoord_comp_contractingSmul, ← Category.assoc, lineCoord_comp_contractingSmul,
      whiskerRight_fst, whiskerRight_snd, unitCoord_comp_mul R 1, Category.assoc, whiskerLeft_fst,
      Category.assoc, whiskerLeft_snd,
      ← Category.assoc, lineCoord_comp_contractingSmul, associator_hom_fst, Category.assoc,
      associator_hom_snd_fst, Category.assoc, associator_hom_snd_snd, _root_.mul_assoc]

end Contracting

section Opposite

variable (π : R)

/-- **The relation of the nodal surface.** In $R[s, t]/(st - \pi)$, the product of the coordinates
$s$ and $t$ is $\pi$. -/
theorem nodeS_mul_nodeT : nodeS R π * nodeT R π = algebraMap R (NodeRing R π) π := by
  rw [nodeS, nodeT, ← map_mul, ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq,
    Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

/-- **Images of the nodal coordinates under the opposite-weight coaction.** The pair
$(T \otimes s, T^{-1} \otimes t)$ of elements of $R[T, T^{-1}] \otimes_R R[s, t]/(st - \pi)$. -/
def oppositeCoactionImages : Fin 2 → LaurentPolynomial R ⊗[R] NodeRing R π :=
  ![(LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R] nodeS R π,
    (LaurentPolynomial.T (-1) : LaurentPolynomial R) ⊗ₜ[R] nodeT R π]

/-- **The opposite-weight coaction respects the nodal relation.** The $R$-algebra map
$R[s, t] \to R[T, T^{-1}] \otimes_R R[s, t]/(st - \pi)$ with $s \mapsto T \otimes s$ and
$t \mapsto T^{-1} \otimes t$ vanishes on the ideal $(st - \pi)$. -/
theorem aeval_oppositeCoactionImages_eq_zero (a : MvPolynomial (Fin 2) R)
    (ha : a ∈ nodeIdeal R π) : MvPolynomial.aeval (oppositeCoactionImages R π) a = 0 := by
  have hT : (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) : LaurentPolynomial R) = 1 := by
    rw [← LaurentPolynomial.T_add]
    simp
  have hrel : MvPolynomial.aeval (oppositeCoactionImages R π)
      (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C π) = 0 := by
    rw [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simp only [oppositeCoactionImages, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Algebra.TensorProduct.tmul_mul_tmul, hT, nodeS_mul_nodeT,
      ← Algebra.TensorProduct.algebraMap_apply', sub_self]
  have hle : nodeIdeal R π ≤
      RingHom.ker (MvPolynomial.aeval (oppositeCoactionImages R π)).toRingHom := by
    change Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C π} ≤ _
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hrel
  exact hle ha

/-- **The opposite-weight coaction.** The $R$-algebra map
$R[s, t]/(st - \pi) \to R[T, T^{-1}] \otimes_R R[s, t]/(st - \pi)$ with $s \mapsto T \otimes s$
and $t \mapsto T^{-1} \otimes t$. -/
def oppositeCoaction : NodeRing R π →ₐ[R] LaurentPolynomial R ⊗[R] NodeRing R π :=
  Ideal.Quotient.liftₐ (nodeIdeal R π) (MvPolynomial.aeval (oppositeCoactionImages R π))
    (aeval_oppositeCoactionImages_eq_zero R π)

/-- **The opposite-weight coaction on $s$.** The opposite-weight coaction sends the coordinate $s$
of $R[s, t]/(st - \pi)$ to $T \otimes s$. -/
theorem oppositeCoaction_nodeS :
    oppositeCoaction R π (nodeS R π) =
      (LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R] nodeS R π := by
  simp only [oppositeCoaction, nodeS, Ideal.Quotient.liftₐ_apply]
  simp [oppositeCoactionImages, nodeS]

/-- **The opposite-weight coaction on $t$.** The opposite-weight coaction sends the coordinate $t$
of $R[s, t]/(st - \pi)$ to $T^{-1} \otimes t$. -/
theorem oppositeCoaction_nodeT :
    oppositeCoaction R π (nodeT R π) =
      (LaurentPolynomial.T (-1) : LaurentPolynomial R) ⊗ₜ[R] nodeT R π := by
  simp only [oppositeCoaction, nodeT, Ideal.Quotient.liftₐ_apply]
  simp [oppositeCoactionImages, nodeT]

/-- **The opposite-weight action map.** For the nodal surface
$X_\pi = \operatorname{Spec} R[s, t]/(st - \pi)$, the morphism of schemes
$\mathbb{G}_{m,R} \times_R X_\pi \to X_\pi$ that is $\operatorname{Spec}$ of the opposite-weight
coaction, $(\lambda, (s, t)) \mapsto (\lambda s, \lambda^{-1} t)$. -/
def oppositeMap : ((multiplicativeGroup R) ⊗ nodeSurface R π).left ⟶ (nodeSurface R π).left :=
  (pullbackSpecIso R (LaurentPolynomial R) (NodeRing R π)).hom ≫
    Spec.map (CommRingCat.ofHom (oppositeCoaction R π).toRingHom)

/-- **The opposite-weight action map lies over $\operatorname{Spec} R$.** The opposite-weight
action map $\mathbb{G}_{m,R} \times_R X_\pi \to X_\pi$ followed by the structure morphism of the
nodal surface $X_\pi$ is the structure morphism of $\mathbb{G}_{m,R} \times_R X_\pi$. -/
theorem oppositeMap_comp_hom :
    oppositeMap R π ≫ (nodeSurface R π).hom =
      ((multiplicativeGroup R) ⊗ nodeSurface R π).hom := by
  have hc : ((oppositeCoaction R π).toRingHom.comp (algebraMap R (NodeRing R π))) =
      algebraMap R (LaurentPolynomial R ⊗[R] NodeRing R π) :=
    (oppositeCoaction R π).comp_algebraMap
  have key : (pullbackSpecIso R (LaurentPolynomial R) (NodeRing R π)).hom ≫
      Spec.map (CommRingCat.ofHom (oppositeCoaction R π).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (NodeRing R π))) =
      pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc]
    exact pullbackSpecIso_hom_base R _ _
  exact (Category.assoc _ _ _).trans key

/-- **The opposite-weight action map on coordinates.** For a morphism of schemes
$\varphi : W \to \mathbb{G}_{m,R} \times_R X_\pi$, with $X_\pi$ the nodal surface, the
coordinates $s$ and $t$ of $\varphi$ followed by the opposite-weight action map are the coordinate
$T$, respectively $T^{-1}$, of the first component of $\varphi$ times the coordinate $s$,
respectively $t$, of its second component. -/
theorem coordinate_comp_oppositeMap {W : Scheme.{u}}
    (φ : W ⟶ ((multiplicativeGroup R) ⊗ nodeSurface R π).left) :
    coordinate (φ ≫ oppositeMap R π) (nodeS R π) =
        coordinate (φ ≫ pullback.fst _ _) (LaurentPolynomial.T 1) *
          coordinate (φ ≫ pullback.snd _ _) (nodeS R π) ∧
      coordinate (φ ≫ oppositeMap R π) (nodeT R π) =
        coordinate (φ ≫ pullback.fst _ _) (LaurentPolynomial.T (-1)) *
          coordinate (φ ≫ pullback.snd _ _) (nodeT R π) := by
  have hs := coordinate_comp_specMap
    (φ ≫ (pullbackSpecIso R (LaurentPolynomial R) (NodeRing R π)).hom)
    (oppositeCoaction R π).toRingHom (nodeS R π)
  have ht := coordinate_comp_specMap
    (φ ≫ (pullbackSpecIso R (LaurentPolynomial R) (NodeRing R π)).hom)
    (oppositeCoaction R π).toRingHom (nodeT R π)
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, oppositeCoaction_nodeS] at hs
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, oppositeCoaction_nodeT] at ht
  exact ⟨(congrArg (fun f => coordinate f (nodeS R π)) (Category.assoc _ _ _).symm).trans
      (hs.trans (coordinate_pullbackSpecIso_tmul R φ _ _)),
    (congrArg (fun f => coordinate f (nodeT R π)) (Category.assoc _ _ _).symm).trans
      (ht.trans (coordinate_pullbackSpecIso_tmul R φ _ _))⟩

/-- **The opposite-weight action map over $\operatorname{Spec} R$.** The opposite-weight action map
$\mathbb{G}_{m,R} \times_R X_\pi \to X_\pi$,
$(\lambda, (s, t)) \mapsto (\lambda s, \lambda^{-1} t)$, on the nodal surface
$X_\pi = \operatorname{Spec} R[s, t]/(st - \pi)$, as a morphism of $R$-schemes. -/
def oppositeSmul : (multiplicativeGroup R) ⊗ nodeSurface R π ⟶ nodeSurface R π :=
  Over.homMk (oppositeMap R π) (oppositeMap_comp_hom R π)

/-- The coordinates `s` and `t` of a point of the nodal surface. -/
private def nodeCoord (b : NodeRing R π) {Y : Over (Spec (.of R))} (f : Y ⟶ nodeSurface R π) :
    Γ(Y.left, ⊤) :=
  coordinate f.left b

private theorem nodeCoord_comp_oppositeSmul {Y : Over (Spec (.of R))}
    (φ : Y ⟶ (multiplicativeGroup R) ⊗ nodeSurface R π) :
    nodeCoord R π (nodeS R π) (φ ≫ oppositeSmul R π) =
        unitCoord R 1 (φ ≫ fst _ _) * nodeCoord R π (nodeS R π) (φ ≫ snd _ _) ∧
      nodeCoord R π (nodeT R π) (φ ≫ oppositeSmul R π) =
        unitCoord R (-1) (φ ≫ fst _ _) * nodeCoord R π (nodeT R π) (φ ≫ snd _ _) :=
  coordinate_comp_oppositeMap R π φ.left

/-- **Morphisms to the nodal surface are determined by the coordinates $s$ and $t$.** Two
morphisms over $\operatorname{Spec} R$ from an $R$-scheme $Y$ to the nodal surface
$\operatorname{Spec} R[s, t]/(st - \pi)$ with the same coordinates $s$ and $t$ are equal. -/
theorem nodeSurface_hom_ext {Y : Over (Spec (.of R))} {f g : Y ⟶ nodeSurface R π}
    (hs : coordinate f.left (nodeS R π) = coordinate g.left (nodeS R π))
    (ht : coordinate f.left (nodeT R π) = coordinate g.left (nodeT R π)) : f = g := by
  ext1
  apply hom_ext_of_coordinate
  have hC : ∀ (k : Y ⟶ nodeSurface R π) (r : R),
      coordinate k.left (algebraMap R (NodeRing R π) r) = coordinate Y.hom r := by
    intro k r
    rw [← Over.w k]
    exact (coordinate_comp_specMap k.left (algebraMap R (NodeRing R π)) r).symm
  let F : NodeRing R π →+* Γ(Y.left, ⊤) :=
    ((Scheme.ΓSpecIso (.of (NodeRing R π))).inv ≫ f.left.appTop).hom
  let G : NodeRing R π →+* Γ(Y.left, ⊤) :=
    ((Scheme.ΓSpecIso (.of (NodeRing R π))).inv ≫ g.left.appTop).hom
  have hFG : F = G := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      have e : Ideal.Quotient.mk (nodeIdeal R π) (MvPolynomial.C r) =
          algebraMap R (NodeRing R π) r := by
        rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      change F (Ideal.Quotient.mk (nodeIdeal R π) (MvPolynomial.C r)) =
        G (Ideal.Quotient.mk (nodeIdeal R π) (MvPolynomial.C r))
      rw [e]
      exact (hC f r).trans (hC g r).symm
    · intro i
      fin_cases i
      · exact hs
      · exact ht
  intro b
  exact congr($hFG b)

private theorem nodeCoord_ext {Y : Over (Spec (.of R))} {f g : Y ⟶ nodeSurface R π}
    (hs : nodeCoord R π (nodeS R π) f = nodeCoord R π (nodeS R π) g)
    (ht : nodeCoord R π (nodeT R π) f = nodeCoord R π (nodeT R π) g) : f = g :=
  nodeSurface_hom_ext R π hs ht

/-- **The weight $(1, -1)$ action of $\mathbb{G}_m$ on the nodal surface.** The map
$(\lambda, (s, t)) \mapsto (\lambda s, \lambda^{-1} t)$ is an action of the group scheme
$\mathbb{G}_{m,R}$ on the nodal surface $\operatorname{Spec} R[s, t]/(st - \pi)$, as a module
object over $\operatorname{Spec} R$: the unit acts trivially and the action is compatible with the
multiplication of $\mathbb{G}_{m,R}$. -/
@[instance_reducible]
def oppositeModObj : ModObj (multiplicativeGroup R) (nodeSurface R π) where
  smul := oppositeSmul R π
  one_smul := by
    change η ▷ nodeSurface R π ≫ oppositeSmul R π = (λ_ (nodeSurface R π)).hom
    apply nodeCoord_ext
    · rw [(nodeCoord_comp_oppositeSmul R π _).1, whiskerRight_fst, whiskerRight_snd,
        unitCoord_comp_one R 1, _root_.one_mul, CartesianMonoidalCategory.leftUnitor_hom]
    · rw [(nodeCoord_comp_oppositeSmul R π _).2, whiskerRight_fst, whiskerRight_snd,
        unitCoord_comp_one R (-1), _root_.one_mul, CartesianMonoidalCategory.leftUnitor_hom]
  mul_smul := by
    change μ ▷ nodeSurface R π ≫ oppositeSmul R π =
      (α_ _ _ (nodeSurface R π)).hom ≫ multiplicativeGroup R ◁ oppositeSmul R π ≫
        oppositeSmul R π
    apply nodeCoord_ext
    · rw [(nodeCoord_comp_oppositeSmul R π _).1, ← Category.assoc,
        (nodeCoord_comp_oppositeSmul R π _).1, whiskerRight_fst, whiskerRight_snd,
        unitCoord_comp_mul R 1, Category.assoc, whiskerLeft_fst, Category.assoc,
        whiskerLeft_snd, ← Category.assoc, (nodeCoord_comp_oppositeSmul R π _).1,
        associator_hom_fst, Category.assoc, associator_hom_snd_fst, Category.assoc,
        associator_hom_snd_snd, _root_.mul_assoc]
    · rw [(nodeCoord_comp_oppositeSmul R π _).2, ← Category.assoc,
        (nodeCoord_comp_oppositeSmul R π _).2, whiskerRight_fst, whiskerRight_snd,
        unitCoord_comp_mul R (-1), Category.assoc, whiskerLeft_fst, Category.assoc,
        whiskerLeft_snd, ← Category.assoc, (nodeCoord_comp_oppositeSmul R π _).2,
        associator_hom_fst, Category.assoc, associator_hom_snd_fst, Category.assoc,
        associator_hom_snd_snd, _root_.mul_assoc]

end Opposite

end MathlibExt.AlgebraicGeometry.ThetaQuotientSources

namespace WantedExt.AlgebraicGeometry.ThetaQuotientSources

open MathlibExt.AlgebraicGeometry.ThetaQuotientSources
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry

/-- The weight-one contracting action of `𝔾ₘ` on `𝔸¹`. -/
@[instance_reducible]
def contractingAction (R : Type) [CommRing R] : ContractingAction R where
  action := contractingModObj R
  map_normalized := rfl
  normalized _ g x h :=
    (coordinate_comp_contractingMap R (pullback.lift g x h)).trans
      (congrArg₂ (· * ·)
        (congrArg (fun f => coordinate f (LaurentPolynomial.T 1)) (pullback.lift_fst _ _ _))
        (congrArg (fun f => coordinate f Polynomial.X) (pullback.lift_snd _ _ _)))

/-- The weight `(1, -1)` action of `𝔾ₘ` on the nodal surface `st = π`. -/
@[instance_reducible]
def oppositeWeightAction (R : Type) [CommRing R] (π : R) : OppositeWeightAction R π where
  action := oppositeModObj R π
  coaction := oppositeCoaction R π
  coaction_s := oppositeCoaction_nodeS R π
  coaction_t := oppositeCoaction_nodeT R π
  map_normalized := rfl
  normalized_s _ g x h :=
    (coordinate_comp_oppositeMap R π (pullback.lift g x h)).1.trans
      (congrArg₂ (· * ·)
        (congrArg (fun f => coordinate f (LaurentPolynomial.T 1)) (pullback.lift_fst _ _ _))
        (congrArg (fun f => coordinate f (nodeS R π)) (pullback.lift_snd _ _ _)))
  normalized_t _ g x h :=
    (coordinate_comp_oppositeMap R π (pullback.lift g x h)).2.trans
      (congrArg₂ (· * ·)
        (congrArg (fun f => coordinate f (LaurentPolynomial.T (-1))) (pullback.lift_fst _ _ _))
        (congrArg (fun f => coordinate f (nodeT R π)) (pullback.lift_snd _ _ _)))

end WantedExt.AlgebraicGeometry.ThetaQuotientSources
