/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.AcyclicModels.Augmented
public import MathlibExt.Algebra.Category.ModuleCat.HomologyZero
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Extending a transformation on native zeroth homology

## References

* J. F. Davis and P. Kirk,
  [*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
  §2.7.1, Theorem 2.38, p. 49.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace AlgebraicTopology.AcyclicModels

universe u v w r s
variable {A : Type u} [Category.{v} A] {R : Type r} [Ring R]
variable (F G : A ⥤ ChainComplex (ModuleCat.{w} R) ℕ)

-- Transpose the two indices so that a homotopy in this category is already natural.
abbrev degree (n : ℕ) := F ⋙ HomologicalComplex.eval _ _ n

@[expose] def diagram : ChainComplex (A ⥤ ModuleCat.{w} R) ℕ where
  X := degree F
  d i j := { app := fun X => (F.obj X).d i j, naturality := fun _ _ f => (F.map f).comm i j }
  shape i j h := NatTrans.ext (funext fun X => (F.obj X).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun X => (F.obj X).d_comp_d i j k)

variable {F G}

def diagramMap (f : F ⟶ G) : diagram F ⟶ diagram G where
  f n :=
    { app := fun X => (f.app X).f n
      naturality := fun _ _ g => congrArg (fun k => k.f n) (f.naturality g) }
  comm' i j _ := NatTrans.ext (funext fun X => (f.app X).comm i j)

private def untranspose (f : diagram F ⟶ diagram G) : F ⟶ G where
  app X :=
    { f := fun n => (f.f n).app X
      comm' := fun i j _ => congrArg (fun k => k.app X) (f.comm i j) }
  naturality _ _ g := HomologicalComplex.hom_ext _ _ fun n => (f.f n).naturality g

/-- **Evaluation of a natural chain homotopy.**
A homotopy in the category of diagrams yields an ordinary chain homotopy on each
object. In every bidegree its operators are the components of one natural transformation.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§2.7.1, Theorem 2.38, p. 49, for uniqueness up to natural chain homotopy. This is the
passage between the two indexings of a functorial complex. -/
def atObject {f g : F ⟶ G} (h : Homotopy (diagramMap f) (diagramMap g)) (X : A) :
    Homotopy (f.app X) (g.app X) := ((evaluation A _).obj X).mapHomotopy h

@[simp] theorem atObject_hom {f g : F ⟶ G} (h : Homotopy (diagramMap f) (diagramMap g))
    (X : A) (i j : ℕ) : (atObject h X).hom i j = (h.hom i j).app X := by rfl

abbrev zeroHomology (F : A ⥤ ChainComplex (ModuleCat.{w} R) ℕ) := F ⋙ homologyFunctor _ _ 0

private def classMap (F : A ⥤ ChainComplex (ModuleCat.{w} R) ℕ) : degree F 0 ⟶ zeroHomology F where
  app X := ChainComplex.homologyZeroClass (F.obj X)
  naturality _ _ f := (ChainComplex.homologyZeroClass_naturality (F.map f)).symm

private lemma cycleExact (K : ChainComplex (ModuleCat.{w} R) ℕ) (n : ℕ)
    (h : IsZero (K.homology (n + 1))) :
    ∀ z, K.d (n + 1) n z = 0 → ∃ y, K.d (n + 2) (n + 1) y = z := by
  have e := (K.exactAt_iff_isZero_homology (n + 1)).mpr h
  rw [K.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp)] at e
  exact (ShortComplex.moduleCat_exact_iff _).mp e

private lemma classExact (G : A ⥤ ChainComplex (ModuleCat.{w} R) ℕ) (M : A)
    (h : ∀ n, IsZero ((G.obj M).homology (n + 1))) : ExactOn (diagram G) (classMap G) M := by
  let K := G.obj M
  let π := ChainComplex.homologyZeroClass K
  let e := ModuleCat.homologyZeroIsoRangeQuotient K
  have eq (x : K.X 0) : e.hom (π x) = (LinearMap.range (K.d 1 0).hom).mkQ x :=
    ConcreteCategory.congr_hom (ModuleCat.homologyZeroIsoRangeQuotient_class K) x
  constructor
  · exact ChainComplex.d_comp_homologyZeroClass K
  · intro z; obtain ⟨x, hx⟩ := (LinearMap.range (K.d 1 0).hom).mkQ_surjective (e.hom z)
    refine ⟨x, e.toLinearEquiv.injective ?_⟩; exact (eq x).trans hx
  · intro z hz; change π z = 0 at hz
    have hz' := eq z; rw [hz, map_zero] at hz'
    exact (Submodule.Quotient.mk_eq_zero _).mp hz'.symm
  · exact fun n => cycleExact K n (h n)

private lemma class_naturality (f : F ⟶ G) :
    classMap F ≫ Functor.whiskerRight f (homologyFunctor _ _ 0) = (diagramMap f).f 0 ≫ classMap G :=
  NatTrans.ext (funext fun X => ChainComplex.homologyZeroClass_naturality (f.app X))

/-- **The acyclic models theorem for a prescribed transformation on zeroth homology.**
Let a functor to nonnegative chain complexes of modules have a basis of model generators
in every degree. Suppose the target has zero positive homology on those models. Every
natural map on zeroth homology is realized by a natural chain map, and any two such
realizations are naturally chain homotopic. There is no acyclicity condition at objects
outside the models. Taking integer modules gives the abelian-group form.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§2.7.1, Theorem 2.38, p. 49, in its augmented form. The prescribed map on ordinary
zeroth homology, with no higher vanishing off the models, is the version derived here. -/
theorem comparison (b : ∀ n, ModelBasis.{u, v, w, r, s} (degree F n))
    (acyclic : ∀ n i k, IsZero ((G.obj ((b n).model i)).homology (k + 1)))
    (φ : zeroHomology F ⟶ zeroHomology G) :
    (∃ τ : F ⟶ G, Functor.whiskerRight τ (homologyFunctor _ _ 0) = φ) ∧
    ∀ τ σ : F ⟶ G, Functor.whiskerRight τ (homologyFunctor _ _ 0) = φ →
      Functor.whiskerRight σ (homologyFunctor _ _ 0) = φ →
      Nonempty (Homotopy (diagramMap τ) (diagramMap σ)) := by
  have ex := fun n i => classExact G ((b n).model i) (acyclic n i)
  constructor
  · obtain ⟨f, eq⟩ := exists_comparison (P := diagram F) b ex (classMap F ≫ φ) (by
      apply NatTrans.ext; funext X
      change (F.obj X).d 1 0 ≫ ChainComplex.homologyZeroClass _ ≫ _ = 0
      rw [ChainComplex.d_comp_homologyZeroClass_assoc, zero_comp])
    refine ⟨untranspose f, NatTrans.ext (funext fun X => ?_)⟩
    let K := F.obj X
    have : Epi (ChainComplex.homologyZeroClass K) :=
      epi_of_isColimit_cofork (ChainComplex.homologyZeroCoforkIsColimit K)
    apply (cancel_epi (ChainComplex.homologyZeroClass K)).mp
    exact (ChainComplex.homologyZeroClass_naturality ((untranspose f).app X)).trans
      (congrArg (fun k => k.app X) eq)
  · intro τ σ hτ hσ
    apply homotopy_of_augmentation (P := diagram F) (Q := diagram G) b ex
    rw [← class_naturality, ← class_naturality, hτ, hσ]

/-- **Acyclic models for complexes of abelian groups.**
For a functor free on model generators in every degree and a target with zero positive
homology there, every natural transformation on $H_0$ lifts to a natural chain map.
Two lifts inducing that transformation admit objectwise chain homotopies whose operators
commute with every morphism. Abelian groups are taken with their integer-module structure.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§2.7.1, Theorem 2.38, p. 49, for augmented comparisons and their homotopy uniqueness.
The version with a prescribed map on $H_0$ is derived here. -/
theorem integer_comparison {F G : A ⥤ ChainComplex (ModuleCat.{w} ℤ) ℕ}
    (b : ∀ n, ModelBasis (degree F n))
    (acyclic : ∀ n i k, IsZero ((G.obj ((b n).model i)).homology (k + 1)))
    (φ : zeroHomology F ⟶ zeroHomology G) :
    (∃ τ : F ⟶ G, ∀ X, homologyMap (τ.app X) 0 = φ.app X) ∧
    ∀ τ σ : F ⟶ G, (∀ X, homologyMap (τ.app X) 0 = φ.app X) →
      (∀ X, homologyMap (σ.app X) 0 = φ.app X) →
      ∃ h : ∀ X, Homotopy (τ.app X) (σ.app X), ∀ {X Y} (f : X ⟶ Y) i j,
        (F.map f).f i ≫ (h Y).hom i j = (h X).hom i j ≫ (G.map f).f j := by
  obtain ⟨ex, uniq⟩ := comparison b acyclic φ
  obtain ⟨τ, eq⟩ := ex
  refine ⟨⟨τ, NatTrans.congr_app eq⟩, fun f g hf hg => ?_⟩
  obtain ⟨h⟩ := uniq f g (NatTrans.ext (funext hf)) (NatTrans.ext (funext hg))
  exact ⟨atObject h, fun a i j => by simp only [atObject_hom]; exact (h.hom i j).naturality a⟩

/-- **Model generators in degree zero detect natural chain homotopy.**
For a source free on models and a target acyclic there in positive degrees, two given
natural chain maps are naturally chain homotopic precisely when they induce the same
homology class on each degree-zero model generator. The test does not inspect other
objects or require equality on chains.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§2.7.1, Theorem 2.38, p. 49. The test by the classes of model generators is derived
from the augmented uniqueness statement. -/
theorem homotopic_iff_model_classes (b : ∀ n, ModelBasis (degree F n))
    (acyclic : ∀ n i k, IsZero ((G.obj ((b n).model i)).homology (k + 1))) (f g : F ⟶ G) :
    Nonempty (Homotopy (diagramMap f) (diagramMap g)) ↔ ∀ i : (b 0).Index,
      let M := (b 0).model i
      let x := ChainComplex.homologyZeroClass (F.obj M) ((b 0).gen i)
      homologyMap (f.app M) 0 x = homologyMap (g.app M) 0 x := by
  refine ⟨fun ⟨h⟩ i => ConcreteCategory.congr_hom ((atObject h _).homologyMap_eq 0) _, ?_⟩
  intro eq
  have z : classMap F ≫ Functor.whiskerRight f (homologyFunctor _ _ 0) =
      classMap F ≫ Functor.whiskerRight g (homologyFunctor _ _ 0) :=
    (b 0).valuesEquiv.injective (funext fun i => by
      rw [(b 0).valuesEquiv_apply (classMap F ≫ Functor.whiskerRight f (homologyFunctor _ _ 0)) i,
        (b 0).valuesEquiv_apply (classMap F ≫ Functor.whiskerRight g (homologyFunctor _ _ 0)) i]
      exact eq i)
  rw [class_naturality, class_naturality] at z
  exact homotopy_of_augmentation (P := diagram F) b
    (fun n i => classExact G _ (acyclic n i)) (diagramMap f) (diagramMap g) z

/-- **Isomorphisms on zeroth homology give natural chain homotopy equivalences.**
Suppose both chain functors are free on models and acyclic in positive degrees on their
own models, and the source is also acyclic on the target models. Then a comparison inducing the
specified isomorphism on zeroth homology has a natural homotopy inverse.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§2.7.1, Theorem 2.38, p. 49, for chain equivalence of free acyclic augmented functors.
The modelwise hypotheses and prescribed isomorphism on zeroth homology are derived here. -/
theorem equivalence_of_comparison (b : ∀ n, ModelBasis (degree F n))
    (c : ∀ n, ModelBasis (degree G n))
    (fg : ∀ n i k, IsZero ((F.obj ((c n).model i)).homology (k + 1)))
    (ff : ∀ n i k, IsZero ((F.obj ((b n).model i)).homology (k + 1)))
    (gg : ∀ n i k, IsZero ((G.obj ((c n).model i)).homology (k + 1)))
    (e : zeroHomology F ≅ zeroHomology G) (f : F ⟶ G)
    (hf : Functor.whiskerRight f (homologyFunctor _ _ 0) = e.hom) :
    ∃ g : G ⟶ F, Functor.whiskerRight g (homologyFunctor _ _ 0) = e.inv ∧
      Nonempty (Homotopy (diagramMap (f ≫ g)) (diagramMap (𝟙 F))) ∧
      Nonempty (Homotopy (diagramMap (g ≫ f)) (diagramMap (𝟙 G))) := by
  obtain ⟨g, hg⟩ := (comparison c fg e.inv).1
  refine ⟨g, hg, (comparison b ff (𝟙 _)).2 _ _ ?_ (by simp),
    (comparison c gg (𝟙 _)).2 _ _ ?_ (by simp)⟩
  · rw [Functor.whiskerRight_comp, hf, hg, e.hom_inv_id]
  · rw [Functor.whiskerRight_comp, hg, hf, e.inv_hom_id]

end AlgebraicTopology.AcyclicModels
