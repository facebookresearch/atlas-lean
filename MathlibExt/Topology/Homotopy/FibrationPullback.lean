/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.TopCat.HomotopyPullback
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.CategoryTheory.LiftingProperties.Basic

/-!
# Comparing the strict and homotopy pullbacks of a fibration

A strict pullback embeds into the compact-open homotopy pullback by taking constant paths.
For a fibration on the left, this inclusion is a homotopy equivalence over the right input.
The inverse lifts the stored path and takes its endpoint. The two inverse homotopies remain
over the right input; no uniqueness of path lifting is needed.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.3,
  Proposition 4.65, p. 408; pp. 406–407 for fiber homotopies and the mapping path space.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Topology ContinuousMap Set
open scoped MonoidalCategory

universe u

namespace TopCat

variable {X Y B : TopCat.{u}} (f : X ⟶ B) (g : Y ⟶ B)

local notation "HP" => homotopyPullback f g
local notation "P" => (pullback f g : TopCat)
local notation "leftP" => homotopyPullbackLeft f g
local notation "rightP" => homotopyPullbackRight f g
local notation "track" => homotopyPullbackPath f g

-- A continuously varying triple of compatible coordinates defines a map to the pullback.
private def assemble {W : TopCat.{u}} (a : W ⟶ X) (b : W ⟶ Y) (p : W ⟶ pathObject B)
    (h₀ : ∀ w, p w 0 = f (a w)) (h₁ : ∀ w, p w 1 = g (b w)) : W ⟶ HP := by
  refine pullback.lift (prod.lift a b) p ?_
  apply prod.hom_ext
  · simp only [Category.assoc, prod.map_fst, pathEndpoints, prod.lift_fst]
    rw [← Category.assoc, prod.lift_fst]
    exact ConcreteCategory.hom_ext _ _ fun w ↦ (h₀ w).symm
  · simp only [Category.assoc, prod.map_snd, pathEndpoints, prod.lift_snd]
    rw [← Category.assoc, prod.lift_snd]
    exact ConcreteCategory.hom_ext _ _ fun w ↦ (h₁ w).symm

private theorem assemble_left {W : TopCat.{u}} (a : W ⟶ X) (b : W ⟶ Y) (p : W ⟶ pathObject B)
    (h₀ h₁) (w : W) : leftP (assemble f g a b p h₀ h₁ w) = a w := by
  have h : assemble f g a b p h₀ h₁ ≫ leftP = a := by simp [assemble, homotopyPullbackLeft]
  exact ConcreteCategory.congr_hom h w

private theorem assemble_right {W : TopCat.{u}} (a : W ⟶ X) (b : W ⟶ Y) (p : W ⟶ pathObject B)
    (h₀ h₁) (w : W) : rightP (assemble f g a b p h₀ h₁ w) = b w := by
  have h : assemble f g a b p h₀ h₁ ≫ rightP = b := by simp [assemble, homotopyPullbackRight]
  exact ConcreteCategory.congr_hom h w

private theorem assemble_track {W : TopCat.{u}} (a : W ⟶ X) (b : W ⟶ Y) (p : W ⟶ pathObject B)
    (h₀ h₁) (w : W) : track (assemble f g a b p h₀ h₁ w) = p w := by
  have h : assemble f g a b p h₀ h₁ ≫ track = p := by simp [assemble, homotopyPullbackPath]
  exact ConcreteCategory.congr_hom h w

private theorem hp_ext {v w : HP} (ha : leftP v = leftP w) (hb : rightP v = rightP w)
    (hp : track v = track w) : v = w := by
  let U := TopCat.of PUnit.{u + 1}
  have h : (TopCat.const v : U ⟶ HP) = TopCat.const w := by
    apply homotopyPullback_hom_ext
    · exact ConcreteCategory.hom_ext _ _ fun _ ↦ ha
    · exact ConcreteCategory.hom_ext _ _ fun _ ↦ hb
    · exact ConcreteCategory.hom_ext _ _ fun _ ↦ hp
  exact ConcreteCategory.congr_hom h PUnit.unit

/-- **Constant paths compare strict and homotopy pullbacks.** For maps $f:X\to B$ and
$g:Y\to B$, a point $(x,y)$ of the strict pullback determines the homotopy-pullback point
with the same two coordinates and the constant path at $f(x)=g(y)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, pp. 407–408, for the inclusion by constant paths in the mapping path
space and its fibers; here the pullback is taken along an arbitrary map. -/
def pullbackToHomotopyPullback : P ⟶ HP :=
  assemble f g (pullback.fst _ _) (pullback.snd _ _)
    (ofHom (ContinuousMap.const'.comp (pullback.fst f g ≫ f).hom))
    (fun _ ↦ rfl) (fun w ↦ ConcreteCategory.congr_hom (pullback.condition (f := f) (g := g)) w)

@[simp] theorem pullbackToHomotopyPullback_left (w : P) :
    leftP (pullbackToHomotopyPullback f g w) = pullback.fst f g w := assemble_left ..

@[simp] theorem pullbackToHomotopyPullback_right (w : P) :
    rightP (pullbackToHomotopyPullback f g w) = pullback.snd f g w := assemble_right ..

@[simp] theorem pullbackToHomotopyPullback_path (w : P) :
    track (pullbackToHomotopyPullback f g w) = ContinuousMap.const I (f (pullback.fst f g w)) :=
  assemble_track ..

private abbrev cyl := TopCat.of (unitInterval × HP)

-- Lift the tautological family of paths, not separate choices for individual points.
private theorem exists_track_lift (hf : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) f) :
    ∃ L : C(unitInterval × HP, X), (∀ w, L (0, w) = leftP w) ∧
      ∀ t w, f (L (t, w)) = track w (I.homeomorph.symm t) := by
  let H : HP ⊗ I ⟶ B := ofHom ((track).hom.uncurry)
  have := hf HP
  have sq : CommSq leftP ι₀ f H := ⟨ConcreteCategory.hom_ext _ _ fun w ↦
    (ConcreteCategory.congr_hom (homotopyPullbackPath_evalZero f g) w).symm⟩
  let L := sq.lift.hom.comp (⟨fun p ↦ (p.2, I.homeomorph.symm p.1),
    continuous_snd.prodMk (I.homeomorph.symm.continuous.comp continuous_fst)⟩ :
    C(unitInterval × HP, (HP ⊗ I : TopCat)))
  exact ⟨L, fun w ↦ ConcreteCategory.congr_hom sq.fac_left w,
    fun t w ↦ ConcreteCategory.congr_hom sq.fac_right (w, I.homeomorph.symm t)⟩

private abbrev tails : C(unitInterval × HP, pathObject B) :=
  (⟨fun p : (unitInterval × HP) × I ↦ track p.1.2
      (I.homeomorph.symm (Icc.convexComb p.1.1 1 (I.homeomorph p.2))),
    continuous_eval.comp (((track).hom.continuous.comp continuous_fst.snd).prodMk
      (I.homeomorph.symm.continuous.comp (Icc.continuous_convexComb_prod.comp
        (continuous_fst.fst.prodMk
          (continuous_const.prodMk (I.homeomorph.continuous.comp continuous_snd))))))⟩ :
      C((unitInterval × HP) × I, B)).curry

private theorem tails_begin (t : unitInterval) (w : HP) :
    tails f g (t, w) 0 = track w (I.homeomorph.symm t) := by simp [tails]
private theorem tails_end (t : unitInterval) (w : HP) :
    tails f g (t, w) 1 = g (rightP w) := by
  simp only [tails, curry_apply, coe_mk, I.homeomorph_one, Icc.convexComb_one]
  exact ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne f g) w
private theorem tails_zero (w : HP) : tails f g (0, w) = track w := by ext t; simp [tails]
private theorem tails_one (w : HP) : tails f g (1, w) = ContinuousMap.const I (g (rightP w)) := by
  ext t; simp only [tails, curry_apply, coe_mk, Icc.convexComb_eq]
  exact ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne f g) w

private theorem strict_ext {v w : P} (ha : pullback.fst f g v = pullback.fst f g w)
    (hb : pullback.snd f g v = pullback.snd f g w) : v = w := by
  apply (homeoOfIso (pullbackIsoProdSubtype f g)).injective
  exact Subtype.ext (Prod.ext ha hb)

/-- **A fibration computes the homotopy pullback by the strict pullback.** Let $f:X\to B$ have
the homotopy lifting property for all spaces and let $g:Y\to B$ be continuous. The inclusion
of the strict pullback into the homotopy pullback by constant paths admits a homotopy inverse
preserving the $Y$ coordinate. Both composites are homotopic to the identities by homotopies
that preserve the $Y$ coordinate at every time. Paths run from $f(x)$ to $g(y)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, Proposition 4.65, p. 408, for the mapping path space and its fibers.
Here the same comparison is made after pullback along $g$. -/
theorem exists_pullbackHomotopyInverse (hf : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) f) :
    ∃ r : HP ⟶ P, (∀ w, pullback.snd f g (r w) = rightP w) ∧
      (pullbackToHomotopyPullback f g ≫ r).hom.HomotopicWith (ContinuousMap.id P)
        (fun k ↦ ∀ w, pullback.snd f g (k w) = pullback.snd f g w) ∧
      (r ≫ pullbackToHomotopyPullback f g).hom.HomotopicWith (ContinuousMap.id HP)
        (fun k ↦ ∀ w, rightP (k w) = rightP w) := by
  obtain ⟨L, h₀, hL⟩ := exists_track_lift f g hf
  let i := pullbackToHomotopyPullback f g
  let a : HP ⟶ X := ofHom (L.comp ⟨fun w ↦ (1, w), continuous_const.prodMk continuous_id⟩)
  have ha (w : HP) : f (L (1, w)) = g (rightP w) := (hL 1 w).trans
    (ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne f g) w)
  let r : HP ⟶ P := pullback.lift a rightP (ConcreteCategory.hom_ext _ _ ha)
  have rl (w : HP) : pullback.fst f g (r w) = L (1, w) := ConcreteCategory.congr_hom
    (show r ≫ pullback.fst _ _ = a from pullback.lift_fst ..) w
  have rr (w : HP) : pullback.snd f g (r w) = rightP w := ConcreteCategory.congr_hom
    (show r ≫ pullback.snd _ _ = rightP from pullback.lift_snd ..) w
  refine ⟨r, rr, HomotopicWith.symm ?_, HomotopicWith.symm ?_⟩
  · -- Over the strict pullback the stored base path is constant. Its lift need not be.
    let l : TopCat.of (unitInterval × P) ⟶ X :=
      ofHom (L.comp ((ContinuousMap.id _).prodMap i.hom))
    let b : TopCat.of (unitInterval × P) ⟶ Y := ofHom ((pullback.snd f g).hom.comp .snd)
    have eq (p : unitInterval × P) : f (l p) = g (b p) := by
      change f (L (p.1, i p.2)) = g (pullback.snd f g p.2)
      rw [hL, show track (i p.2) = _ from pullbackToHomotopyPullback_path f g p.2]
      exact ConcreteCategory.congr_hom (pullback.condition (f := f) (g := g)) p.2
    let T := pullback.lift l b (ConcreteCategory.hom_ext _ _ eq)
    have tl (p : unitInterval × P) : pullback.fst f g (T p) = L (p.1, i p.2) :=
      ConcreteCategory.congr_hom (show T ≫ pullback.fst _ _ = l from pullback.lift_fst ..) p
    have tr (p : unitInterval × P) : pullback.snd f g (T p) = pullback.snd f g p.2 :=
      ConcreteCategory.congr_hom (show T ≫ pullback.snd _ _ = b from pullback.lift_snd ..) p
    refine ⟨{ toContinuousMap := T.hom
              map_zero_left := fun w ↦ strict_ext f g
                ((tl (0, w)).trans ((h₀ _).trans (pullbackToHomotopyPullback_left f g w))) (tr _)
              map_one_left := fun w ↦ strict_ext f g ((tl (1, w)).trans (rl _).symm)
                ((tr _).trans ((rr _).trans (pullbackToHomotopyPullback_right f g w)).symm)
              prop' := fun t w ↦ tr (t, w) }⟩
  · let l : cyl f g ⟶ X := ofHom L
    let b : cyl f g ⟶ Y := ofHom ((rightP).hom.comp .snd)
    let p : cyl f g ⟶ pathObject B := ofHom (tails f g)
    let H := assemble f g l b p (fun z ↦ (tails_begin f g z.1 z.2).trans (hL z.1 z.2).symm)
      (fun z ↦ tails_end f g z.1 z.2)
    have hl (t w) : leftP (H (t, w)) = L (t, w) := assemble_left ..
    have hr (t w) : rightP (H (t, w)) = rightP w := assemble_right ..
    have hp (t w) : track (H (t, w)) = tails f g (t, w) := assemble_track ..
    refine ⟨{ toContinuousMap := H.hom
              map_zero_left := fun w ↦ hp_ext f g ((hl 0 w).trans (h₀ w)) (hr 0 w)
                ((hp 0 w).trans (tails_zero f g w))
              map_one_left := ?_
              prop' := hr }⟩
    intro w; apply hp_ext f g
    · exact (hl 1 w).trans ((pullbackToHomotopyPullback_left f g (r w)).trans (rl w)).symm
    · exact (hr 1 w).trans ((pullbackToHomotopyPullback_right f g (r w)).trans (rr w)).symm
    · refine ((hp 1 w).trans (tails_one f g w)).trans ?_
      change ContinuousMap.const I (g (rightP w)) = track (i (r w))
      rw [show track (i (r w)) = _ from pullbackToHomotopyPullback_path f g (r w), rl, ha]

-- The first pullback projection recovers the two coordinates of every strict point.
theorem isEmbedding_pullbackToHomotopyPullback : IsEmbedding (pullbackToHomotopyPullback f g) := by
  let pr : HP ⟶ X ⨯ Y := pullback.fst _ _
  apply IsEmbedding.of_comp (pullbackToHomotopyPullback f g).hom.continuous pr.hom.continuous
  have h : pullbackToHomotopyPullback f g ≫ pr =
      prod.lift (pullback.fst f g) (pullback.snd f g) := by
    change assemble .. ≫ pullback.fst _ _ = _
    simp [assemble]
  exact (congrArg (fun k : P ⟶ X ⨯ Y ↦ IsEmbedding k) h).mpr (isEmbedding_pullback_to_prod f g)

-- Keep the forward map prescribed, rather than selecting an unspecified equivalence.
def pullbackHomotopyEquiv (hf : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) f) :
    HomotopyEquiv P HP :=
  let h := exists_pullbackHomotopyInverse f g hf
  ⟨(pullbackToHomotopyPullback f g).hom, h.choose.hom, h.choose_spec.2.1.map (·.toHomotopy),
    h.choose_spec.2.2.map (·.toHomotopy)⟩

@[simp] theorem pullbackHomotopyEquiv_apply (hf) (z : P) :
    pullbackHomotopyEquiv f g hf z = pullbackToHomotopyPullback f g z := by
  unfold pullbackHomotopyEquiv; rfl

private abbrev fiberPoint (b : B) := (TopCat.const b : TopCat.of PUnit.{u + 1} ⟶ B)

private def strictFiberHomeo (b : B) : (f ⁻¹' {b}) ≃ₜ (pullback f (fiberPoint b) : TopCat) := by
  have he : IsEmbedding (fiberPoint b) :=
    ⟨⟨Subsingleton.elim _ _⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hr : range (fiberPoint b) = {b} := range_const
  let e := pullbackHomeoPreimage f f.hom.continuous (fiberPoint b) he
  exact ((Homeomorph.setCongr (congrArg (fun S ↦ f ⁻¹' S) hr.symm)).trans e.symm).trans
    (homeoOfIso (pullbackIsoProdSubtype f (fiberPoint b))).symm

/-- **The fiber of a fibration is equivalent to its homotopy fiber.** Let $f:X\to B$ have the
homotopy lifting property for all spaces. For each $b\in B$, the strict fiber $f^{-1}(b)$
is homotopy equivalent to the homotopy fiber consisting of points $x$ together with paths
from $f(x)$ to $b$. The forward map sends a fiber point to itself with the constant path.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, Proposition 4.65, p. 408, for the fiber comparison. -/
def fiberHomotopyEquiv (hf : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) f) (b : B) :
    HomotopyEquiv (f ⁻¹' {b}) (homotopyFiber f b) :=
  (strictFiberHomeo f b).toHomotopyEquiv.trans (pullbackHomotopyEquiv f (fiberPoint b) hf)

@[simp] theorem fiberHomotopyEquiv_total (hf) (b : B) (x : f ⁻¹' {b}) :
    homotopyFiberToTotal f b (fiberHomotopyEquiv f hf b x) = x.val := by
  change homotopyPullbackLeft f (fiberPoint b)
    (pullbackHomotopyEquiv f (fiberPoint b) hf (strictFiberHomeo f b x)) = _
  rw [pullbackHomotopyEquiv_apply, pullbackToHomotopyPullback_left]
  exact pullbackIsoProdSubtype_inv_fst_apply f (fiberPoint b) _

@[simp] theorem fiberHomotopyEquiv_path (hf) (b : B) (x : f ⁻¹' {b}) :
    homotopyFiberPath f b (fiberHomotopyEquiv f hf b x) = ContinuousMap.const I b := by
  change homotopyPullbackPath f (fiberPoint b)
    (pullbackHomotopyEquiv f (fiberPoint b) hf (strictFiberHomeo f b x)) = _
  rw [pullbackHomotopyEquiv_apply, pullbackToHomotopyPullback_path]
  exact congrArg (ContinuousMap.const I) ((congrArg f
    (pullbackIsoProdSubtype_inv_fst_apply f (fiberPoint b) _)).trans x.2)

-- Pullback along the identity is the mapping path space: the right coordinate is determined
-- by the endpoint of the stored path. Pulling back strictly along the identity gives X.
private abbrev fstIso := asIso (pullback.fst f (𝟙 B))

def mappingPathInclusion : X ⟶ homotopyPullback f (𝟙 B) :=
  (fstIso f).inv ≫ pullbackToHomotopyPullback f (𝟙 B)

private theorem fstInv (x : X) : pullback.fst f (𝟙 B) ((fstIso f).inv x) = x :=
  ConcreteCategory.congr_hom (fstIso f).inv_hom_id x

private theorem snd_eq (w : (pullback f (𝟙 B) : TopCat)) :
    pullback.snd f (𝟙 B) w = f (pullback.fst f (𝟙 B) w) :=
  (ConcreteCategory.congr_hom (pullback.condition (f := f) (g := 𝟙 B)) w).symm

@[simp] theorem mappingPathInclusion_left (x : X) :
    homotopyPullbackLeft f (𝟙 B) (mappingPathInclusion f x) = x :=
  (pullbackToHomotopyPullback_left f (𝟙 B) _).trans (fstInv f x)

@[simp] theorem mappingPathInclusion_path (x : X) :
    homotopyPullbackPath f (𝟙 B) (mappingPathInclusion f x) = ContinuousMap.const I (f x) :=
  (pullbackToHomotopyPullback_path f (𝟙 B) _).trans
    (congrArg (fun z ↦ ContinuousMap.const I (f z)) (fstInv f x))

@[simp] theorem mappingPathInclusion_endpoint (x : X) :
    homotopyPullbackRight f (𝟙 B) (mappingPathInclusion f x) = f x :=
  (pullbackToHomotopyPullback_right f (𝟙 B) _).trans ((snd_eq f _).trans (congrArg f (fstInv f x)))

/-- **The mapping path replacement of a fibration is equivalent over its base.** Suppose
$f:X\to B$ has the homotopy lifting property for all spaces. Include $X$ into its mapping
path space by $x\mapsto(x,\mathrm{const}_{f(x)})$ and project the latter to $B$ by path
endpoint. There is a continuous inverse up to homotopy over $B$: it preserves the base, and
both inverse homotopies leave the projection to $B$ unchanged at every time.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, Proposition 4.65, p. 408. -/
theorem exists_mappingPathInverse (hf : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) f) :
    ∃ r : homotopyPullback f (𝟙 B) ⟶ X, r ≫ f = homotopyPullbackRight f (𝟙 B) ∧
      (mappingPathInclusion f ≫ r).hom.HomotopicWith (ContinuousMap.id X)
        (fun k ↦ ∀ x, f (k x) = f x) ∧
      (r ≫ mappingPathInclusion f).hom.HomotopicWith (ContinuousMap.id _)
        (fun k ↦ ∀ w, homotopyPullbackRight f (𝟙 B) (k w) = homotopyPullbackRight f (𝟙 B) w) := by
  let e := fstIso f
  obtain ⟨r, hr, ⟨H⟩, G⟩ := exists_pullbackHomotopyInverse f (𝟙 B) hf
  refine ⟨r ≫ e.hom, ConcreteCategory.hom_ext _ _ (fun w ↦ (snd_eq f (r w)).symm.trans (hr w)),
    ⟨?_⟩, ?_⟩
  · exact { toFun p := e.hom (H (p.1, e.inv p.2))
            continuous_toFun := e.hom.hom.continuous.comp (H.continuous.comp
              (continuous_fst.prodMk (e.inv.hom.continuous.comp continuous_snd)))
            map_zero_left := fun x ↦ congrArg e.hom (H.apply_zero (e.inv x))
            map_one_left := fun x ↦ (congrArg e.hom (H.apply_one (e.inv x))).trans (fstInv f x)
            prop' := fun t x ↦ (snd_eq f _).symm.trans ((H.prop t (e.inv x)).trans
              ((snd_eq f _).trans (congrArg f (fstInv f x)))) }
  · simpa only [e, mappingPathInclusion, Category.assoc, Iso.hom_inv_id_assoc] using G

end TopCat
