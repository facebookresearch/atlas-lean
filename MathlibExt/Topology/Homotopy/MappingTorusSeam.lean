/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! # The marked fiber and stable loop in a mapping torus -/
noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits Topology FundamentalGroup
open scoped unitInterval
namespace MappingTorusPresentation

universe u

variable {X : Type u} [TopologicalSpace X]

public def bottom : TopCat.of X ⟶ TopCat.of (I × X) :=
  TopCat.ofHom ⟨fun x ↦ (0, x), continuous_const.prodMk continuous_id⟩
public def top (f : C(X, X)) : TopCat.of X ⟶ TopCat.of (I × X) :=
  TopCat.ofHom ⟨fun x ↦ (1, f x), continuous_const.prodMk f.continuous⟩

public theorem bottom_at (x : X) : bottom x = (0, x) := by unfold bottom; rfl
public theorem top_at (f : C(X, X)) (x : X) : top f x = (1, f x) := by unfold top; rfl

public def cylinder (f : C(X, X)) : C(I × X, (coequalizer bottom (top f) : TopCat.{u})) :=
  (coequalizer.π bottom (top f)).hom
public theorem cylinder_quotient (f : C(X, X)) : IsQuotientMap (cylinder f) :=
  TopCat.isQuotientMap_of_isColimit_cofork (Cofork.ofπ _ (coequalizer.condition bottom (top f)))
    (coequalizerIsCoequalizer bottom (top f))
public theorem ends (f : C(X, X)) (x : X) : cylinder f (0, x) = cylinder f (1, f x) :=
  ConcreteCategory.congr_hom (coequalizer.condition bottom (top f)) x

-- Normalize just the bottom end, leaving each interior representative alone. Indiscrete
-- topology is used on the *set of labels* so no continuity of this normalization is assumed.
private def normal (f : C(X, X)) (p : I × X) : I × X := if p.1 = 0 then (1, f p.2) else p
private lemma normal_at (f : C(X, X)) (p : I × X) : cylinder f (normal f p) = cylinder f p := by
  unfold normal; split_ifs with h
  · obtain ⟨t, x⟩ := p; change t = 0 at h; subst t; exact (ends f x).symm
  · rfl
private structure Tag (X : Type*) where
  val : I × X
private instance : TopologicalSpace (Tag X) := ⊤
private lemma fibers (f : C(X, X))
    (p q : I × X) : cylinder f p = cylinder f q ↔ normal f p = normal f q := by
  refine ⟨fun e ↦ ?_, fun h ↦ (normal_at f p).symm.trans ((congrArg (cylinder f) h).trans
    (normal_at f q))⟩
  let Z := TopCat.of (Tag X)
  let k : TopCat.of (I × X) ⟶ Z := TopCat.ofHom ⟨fun p ↦ ⟨normal f p⟩, continuous_top⟩
  have eq : bottom ≫ k = top f ≫ k := by
    apply TopCat.hom_ext; apply ContinuousMap.ext; intro x; apply congrArg Tag.mk
    change normal f (0, x) = normal f (1, f x); simp [normal]
  let v := coequalizer.desc k eq
  have atp (a : I × X) : v (cylinder f a) = (⟨normal f a⟩ : Tag X) :=
    ConcreteCategory.congr_hom (coequalizer.π_desc k eq) a
  exact congrArg Tag.val ((atp p).symm.trans ((congrArg v e).trans (atp q)))

public def fiber (f : C(X, X)) : C(X, (coequalizer bottom (top f) : TopCat.{u})) :=
  (cylinder f).comp ((ContinuousMap.const X (1 : I)).prodMk (ContinuousMap.id X))
@[simp] public theorem fiber_apply (f : C(X, X)) (x : X) : fiber f x = cylinder f (1, x) := by
  unfold fiber; rfl

public def slide (f : C(X, X)) : (fiber f).Homotopy ((fiber f).comp f) where
  toFun p := cylinder f (unitInterval.symm p.1, p.2)
  continuous_toFun :=
    (cylinder f).continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  map_zero_left x := by rw [unitInterval.symm_zero]; rfl
  map_one_left x := by rw [unitInterval.symm_one]; exact ends f x
public def stable (f : C(X, X)) (b : X) (hb : f b = b) : FundamentalGroup _ (fiber f b) :=
  fromPath (.mk (((slide f).evalAt b).cast rfl (congrArg (fiber f) hb.symm)))

/-- **The decreasing-time loop conjugates fiber loops by the induced endomorphism.**
Identify $(0,x)$ with $(1,f(x))$ in the cylinder. If $f$ fixes the basepoint, the loop
along the basepoint from time one to time zero conjugates each time-one fiber class to
its image under $f_*$. The endomorphism need not be injective.

Source: Derived for the presentations posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 11, p. 53. -/
public theorem conjugates (f : C(X, X)) (b : X) (hb : f b = b) (g : FundamentalGroup X b) :
    stable f b hb * map (fiber f) b g * (stable f b hb)⁻¹ = map (fiber f) b (mapOfEq f hb g) := by
  have h := mapOfEq_homotopy_naturality (slide f) b rfl (congrArg (fiber f) hb) g
  rw [mapOfEq_comp f (fiber f) hb rfl _, mapOfEq_rfl] at h
  exact h

/-- **Equality of cylinder representatives in the mapping torus.**
Replace every bottom point $(0,x)$ by $(1,f(x))$ and leave every other point unchanged.
Two points of the cylinder have the same image in the mapping torus exactly when the
resulting representatives agree. No injectivity or surjectivity of $f$ is required.

Source: Derived for the presentations posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 11, p. 53. -/
public theorem cylinder_eq (f : C(X, X)) (p q : I × X) : cylinder f p = cylinder f q ↔
    (if p.1 = 0 then (1, f p.2) else p) = (if q.1 = 0 then (1, f q.2) else q) := fibers f p q

public theorem slide_at (f : C(X, X)) (x : X) (s : I) :
    slide f (s, x) = cylinder f (unitInterval.symm s, x) := by unfold slide; rfl
public theorem stable_eq (f : C(X, X)) (b : X) (hb : f b = b) : stable f b hb =
    fromPath (.mk (((slide f).evalAt b).cast rfl (congrArg (fiber f) hb.symm))) := by
      unfold stable; rfl

end MappingTorusPresentation
end
