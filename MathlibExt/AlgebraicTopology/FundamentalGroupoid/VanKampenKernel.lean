/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.VanKampen
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# The van Kampen kernel for two open sets

For an open cover by two path-connected sets with path-connected intersection, the kernel of
the canonical map from the free product of the two based fundamental groups is normally generated
by the relations identifying the two images of every loop class from the intersection.

The proof uses the pushout of fundamental groupoids. Choose paths from the basepoint to points of
the overlap first, then extend these choices to each open set. The corresponding functors into
a one-object groupoid agree on the overlap and therefore glue. Applying this to the quotient by
the overlap relations shows that no further relations lie in the kernel.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.2,
  Theorem 1.20, p. 43, and the two-set case following Example 1.22, p. 44.
  Page numbers here are those of that edition.
-/

public section

open CategoryTheory Set
open MathlibExt.Topology.Homotopy.VanKampenWanted

noncomputable section

namespace FundamentalGroup
namespace TwoSet

variable {G : Type*} [Group G]
variable {S T X : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace X]

private abbrev Frame (b : T) := ∀ y : T, FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk y

private def frame [PathConnectedSpace T] (b : T) : Frame b := by
  classical
  intro y
  exact if h : y = b then eqToHom (congrArg FundamentalGroupoid.mk h.symm)
    else .mk (PathConnectedSpace.somePath b y)

private lemma frame_self [PathConnectedSpace T] (b : T) : frame b b = 𝟙 _ := by simp [frame]

private def framed (b : T) (s : Frame b) (φ : FundamentalGroup T b →* G) :
    FundamentalGroupoid T ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {a c} f := φ (.of (s a.as ≫ f ≫ inv (s c.as)))
  map_id a := by
    change φ (.of (_ ≫ 𝟙 _ ≫ _)) = 1
    simp only [Category.id_comp, IsIso.hom_inv_id]
    exact φ.map_one
  map_comp {a b' c} f g := by
    change φ (.of (_ ≫ (f ≫ g) ≫ _)) = φ _ * φ _
    rw [← map_mul]
    congr 1
    apply End.ext
    change _ = (s a.as ≫ f ≫ inv (s b'.as)) ≫ s b'.as ≫ g ≫ inv (s c.as)
    simp

private lemma framed_restrict (i : C(S, T)) (b : S) (s : Frame b) (t : Frame (i b))
    (ht : ∀ z, t (i z) = (FundamentalGroupoid.map i).map (s z))
    (φ : FundamentalGroup T (i b) →* G) :
    FundamentalGroupoid.map i ⋙ framed _ t φ = framed b s (φ.comp (map i b)) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro a c f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change φ (.of (t (i a.as) ≫ (FundamentalGroupoid.map i).map f ≫
    inv (X := FundamentalGroupoid.mk (i b)) (Y := .mk (i c.as)) (t (i c.as)))) =
    φ (.of ((FundamentalGroupoid.map i).map (s a.as ≫ f ≫ inv (s c.as))))
  simp only [ht, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_inv]
  rfl

private def extendFrame {A W : Set X} (hWA : W ⊆ A) (b : W) (s : Frame b)
    [PathConnectedSpace A] : Frame (ContinuousMap.inclusion hWA b) := by
  classical
  intro y
  exact if h : (y : X) ∈ W then (FundamentalGroupoid.map (ContinuousMap.inclusion hWA)).map
    (X := .mk b) (Y := .mk (⟨(y : X), h⟩ : W)) (s ⟨(y : X), h⟩) else frame _ y

private lemma extendFrame_on {A W : Set X} (hWA : W ⊆ A) (b : W) (s : Frame b)
    [PathConnectedSpace A] (z : W) :
    extendFrame hWA b s (ContinuousMap.inclusion hWA z) =
      (FundamentalGroupoid.map (ContinuousMap.inclusion hWA)).map
        (X := .mk b) (Y := .mk z) (s z) := by
  simp [extendFrame, z.property]
  rfl

private def evalBase (b : T) (F : FundamentalGroupoid T ⥤ SingleObj G) :
    FundamentalGroup T b →* G where
  toFun p := F.map p.asHom
  map_one' := F.map_id _
  map_mul' p q := F.map_comp q.asHom p.asHom

private lemma evalBase_framed (b : T) (s : Frame b) (hs : s b = 𝟙 _)
    (φ : FundamentalGroup T b →* G) :
    evalBase b (framed b s φ) = φ := by
  ext p
  change φ (.of (s b ≫ p.asHom ≫ inv (s b))) = φ p
  simp [hs]

private lemma exists_extension {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = univ) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] (b : (U ∩ V : Set X))
    (φ : FundamentalGroup U (inclusionInterLeft U V b) →* G)
    (ψ : FundamentalGroup V (inclusionInterRight U V b) →* G)
    (h : φ.comp (map (inclusionInterLeft U V) b) = ψ.comp (map (inclusionInterRight U V) b)) :
    ∃ θ : FundamentalGroup X b.val →* G,
      θ.comp (map (inclusionSub U) (inclusionInterLeft U V b)) = φ ∧
      θ.comp (map (inclusionSub V) (inclusionInterRight U V b)) = ψ := by
  let s := frame b
  let t := extendFrame (X := X) (inter_subset_left : U ∩ V ⊆ U) b s
  let u := extendFrame (inter_subset_right : U ∩ V ⊆ V) b s
  let F := framed _ t φ
  let F' := framed _ u ψ
  have compat : FundamentalGroupoid.map (inclusionInterLeft U V) ⋙ F =
      FundamentalGroupoid.map (inclusionInterRight U V) ⋙ F' := by
    exact (framed_restrict (inclusionInterLeft U V) b s t (extendFrame_on _ b s) φ).trans
      ((congrArg (framed b s) h).trans (framed_restrict (inclusionInterRight U V) b s u
        (extendFrame_on _ b s) ψ).symm)
  obtain ⟨P, hP, _⟩ :=
    (seifert_vanKampen_fundamentalGroupoid_universalProperty hU hV hc F F' compat).2
  refine ⟨evalBase b.val P, ?_, ?_⟩
  · change evalBase _ (FundamentalGroupoid.map (inclusionSub U) ⋙ P) = φ
    rw [hP.1]
    apply evalBase_framed
    change extendFrame _ b s (ContinuousMap.inclusion _ b) = _
    rw [extendFrame_on, show s b = 𝟙 _ from frame_self b]
    rfl
  · change evalBase _ (FundamentalGroupoid.map (inclusionSub V) ⋙ P) = ψ
    rw [hP.2]
    apply evalBase_framed
    change extendFrame _ b s (ContinuousMap.inclusion _ b) = _
    rw [extendFrame_on, show s b = 𝟙 _ from frame_self b]
    rfl

open Monoid.Coprod

private abbrev relators {A B D : Type*} [Group A] [Group B] [Monoid D] (i : D →* A) (j : D →* B) :
    Set (Monoid.Coprod A B) := range fun w ↦ inl (i w) * (inr (j w))⁻¹

private lemma kernel_calc {A B D P : Type*} [Group A] [Group B] [Monoid D] [Group P]
    (i : D →* A) (j : D →* B) (l : A →* P) (r : B →* P)
    (hc : l.comp i = r.comp j)
    (ext : ∀ (f : A →* Monoid.Coprod A B ⧸ Subgroup.normalClosure (relators i j))
      (g : B →* Monoid.Coprod A B ⧸ Subgroup.normalClosure (relators i j)),
      f.comp i = g.comp j → ∃ θ : P →* _, θ.comp l = f ∧ θ.comp r = g) :
    (lift l r).ker = Subgroup.normalClosure (relators i j) := by
  let N := Subgroup.normalClosure (relators i j)
  let q := QuotientGroup.mk' N
  have hfg : (q.comp inl).comp i = (q.comp inr).comp j := by
    ext w
    change q (inl (i w)) = q (inr (j w))
    apply mul_inv_eq_one.mp
    rw [← map_inv, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (mem_range_self w))
  obtain ⟨θ, hθl, hθr⟩ := ext (q.comp inl) (q.comp inr) hfg
  have hθ : θ.comp (lift l r) = q := Monoid.Coprod.hom_ext hθl hθr
  apply le_antisymm
  · intro z hz
    apply (QuotientGroup.eq_one_iff z).mp
    change q z = 1
    rw [← hθ, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hz, map_one]
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w, rfl⟩
    change lift l r (inl (i w) * (inr (j w))⁻¹) = 1
    rw [map_mul, map_inv, lift_apply_inl, lift_apply_inr]
    exact mul_inv_eq_one.mpr (DFunLike.congr_fun hc w)

end TwoSet

open TwoSet Monoid.Coprod

variable {X : Type*} [TopologicalSpace X]

/-- **Kernel of the two-set van Kampen map.** Let $U$ and $V$ be path-connected open subsets
covering a space $X$. Suppose $U \cap V$ is path-connected, and fix $x$ in the intersection.
Write $i_U$ and $i_V$ for the maps from $\pi_1(U\cap V,x)$ into $\pi_1(U,x)$ and $\pi_1(V,x)$
induced by inclusion. In the free product $\pi_1(U,x)*\pi_1(V,x)$, the kernel of the
inclusion-induced map to $\pi_1(X,x)$ is the normal closure of the elements $i_U(w)i_V(w)^{-1}$
for $w\in\pi_1(U\cap V,x)$, with each factor included in the free product.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Theorem 1.20, p. 43, specialized to two open sets on p. 44. -/
theorem ker_vanKampen_two (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)
    (pcU : IsPathConnected U) (pcV : IsPathConnected V) (pcW : IsPathConnected (U ∩ V))
    (b : (U ∩ V : Set X)) :
    let i := map (inclusionInterLeft U V) b
    let j := map (inclusionInterRight U V) b
    let l := map (inclusionSub U) (inclusionInterLeft U V b)
    let r := map (inclusionSub V) (inclusionInterRight U V b)
    (Monoid.Coprod.lift l r).ker = Subgroup.normalClosure
      (Set.range fun w : FundamentalGroup (U ∩ V : Set X) b ↦ inl (i w) * (inr (j w))⁻¹) := by
  have := isPathConnected_iff_pathConnectedSpace.mp pcU
  have := isPathConnected_iff_pathConnectedSpace.mp pcV
  have := isPathConnected_iff_pathConnectedSpace.mp pcW
  apply kernel_calc
  · apply MonoidHom.ext
    intro w
    apply End.ext
    change (w.asHom.map (inclusionInterLeft U V)).map (inclusionSub U) =
      (w.asHom.map (inclusionInterRight U V)).map (inclusionSub V)
    rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
    rfl
  · exact exists_extension hU hV hc b

end FundamentalGroup
