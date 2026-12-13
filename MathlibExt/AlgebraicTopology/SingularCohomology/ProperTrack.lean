/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.ProperPullback
import MathlibExt.AlgebraicTopology.SingularHomology.EilenbergSteenrod
import MathlibExt.Algebra.Homology.LinearHomCochainComplex
import Mathlib.Topology.Maps.Proper.Basic

/-! # Compact bounds for a homotopy and invariance of proper pullback -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite Set TopologicalSpace Topology
namespace AlgebraicTopology.CompactPullback
universe u
variable {X Y : TopCat.{u}} {f g : X ⟶ Y}

private lemma slice_preimage (H : TopCat.Homotopy f g)
    (hH : ∀ K : Compacts Y, IsCompact (H ⁻¹' (K : Set Y))) (t : unitInterval) (K : Compacts Y) :
    IsCompact ((fun x => H (t, x)) ⁻¹' (K : Set Y)) := by
  have emb : IsClosedEmbedding (Prod.mk t : X → unitInterval × X) := by
    refine ⟨isEmbedding_prodMkRight _, ?_⟩
    have e : range (Prod.mk t : X → unitInterval × X) = Prod.fst ⁻¹' {t} := by
      ext p; exact ⟨fun ⟨x, h⟩ => (congrArg Prod.fst h).symm, fun h => ⟨p.2, Prod.ext h.symm rfl⟩⟩
    rw [e]; exact isClosed_singleton.preimage continuous_fst
  exact emb.isCompact_preimage (hH K)

lemma start_preimage (H : TopCat.Homotopy f g)
    (hH : ∀ K : Compacts Y, IsCompact (H ⁻¹' (K : Set Y))) (K : Compacts Y) :
    IsCompact (f ⁻¹' (K : Set Y)) := by simpa using slice_preimage H hH 0 K
lemma end_preimage (H : TopCat.Homotopy f g)
    (hH : ∀ K : Compacts Y, IsCompact (H ⁻¹' (K : Set Y))) (K : Compacts Y) :
    IsCompact (g ⁻¹' (K : Set Y)) := by simpa using slice_preimage H hH 1 K

/-- **One compact bound contains every visit to a target support during a proper homotopy.**
Let $H:I\times X\to Y$ be continuous with compact inverse images of compact sets.
For compact $K\subseteq Y$, project $H^{-1}K$ to $X$. The projection is compact and contains
precisely the points $x$ for which $H(t,x)\in K$ at some time $t$. Thus every time slice
maps the complement of this one bound into $Y\setminus K$.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, pp. 334–335, on properness of the whole homotopy; the projected
bound realizes the compact-complement description of §3.3, pp. 244–245. -/
@[expose] def track (H : TopCat.Homotopy f g)
    (hH : ∀ K : Compacts Y, IsCompact (H ⁻¹' (K : Set Y))) (K : Compacts Y) : Compacts X :=
  Compacts.map Prod.snd continuous_snd ⟨H ⁻¹' (K : Set Y), hH K⟩

lemma mem_track (H : TopCat.Homotopy f g)
    (hH : ∀ K : Compacts Y, IsCompact (H ⁻¹' (K : Set Y))) (K : Compacts Y) (x : X) :
    x ∈ track H hH K ↔ ∃ t : unitInterval, H (t, x) ∈ K := by
  constructor
  · rintro ⟨⟨t, y⟩, hy, h⟩; change y = x at h; subst y; exact ⟨t, hy⟩
  · rintro ⟨t, ht⟩; exact ⟨(t, x), ht, rfl⟩

variable (G : AddCommGrpCat.{u}) (n : ℕ)

private def onPair (H : TopCat.Homotopy f g) (K : Compacts Y) (L : Compacts X)
    (h : ∀ t : unitInterval, ∀ x : X, H (t, x) ∈ K → x ∈ L)
    (h₀ : f ⁻¹' (K : Set Y) ⊆ L) (h₁ : g ⁻¹' (K : Set Y) ⊆ L) :
    TopPair.Homotopy (pairMap f K L h₀) (pairMap g K L h₁) where
  fst := H
  snd := { toFun := fun p => ⟨H (p.1, p.2.val), fun e => p.2.property (h p.1 _ e)⟩
           continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
             (continuous_subtype_val.comp continuous_snd))).subtype_mk _
           map_zero_left := fun x => Subtype.ext (H.apply_zero x.val)
           map_one_left := fun x => Subtype.ext (H.apply_one x.val) }
  w := rfl

/-- **Uniformly bounded tracks identify the endpoint pullbacks at a common support.**
For a homotopy $H:I\times X\to Y$, fix a compact $K\subseteq Y$. Suppose a compact
$L\subseteq X$ contains every $x$ for which the track of $x$ meets $K$. Then the two
endpoint maps induce the same pullback from $H^n(Y,Y\setminus K;G)$ to
$H^n(X,X\setminus L;G)$. This single-stage statement does not require the entire homotopy
to be proper for other compact target sets.

Source: Derived from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, pp. 334–335, by applying homotopy invariance of relative cohomology to the complements. -/
theorem pullAt_homotopy (H : TopCat.Homotopy f g) (K : Compacts Y) (L : Compacts X)
    (h : ∀ t : unitInterval, ∀ x : X, H (t, x) ∈ K → x ∈ L) :
    pullAt G n f K L (fun x hx => h 0 x (by simpa using hx)) =
      pullAt G n g K L (fun x hx => h 1 x (by simpa using hx)) := by
  let F := onPair H K L h (fun x hx => h 0 x (by simpa using hx))
    (fun x hx => h 1 x (by simpa using hx))
  let c := relativeSingularChainMapHomotopy (singularIntegralCoefficients : AddCommGrpCat.{u}) F
  exact ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomotopy
    (c.mapLinearHomCochainComplex ℤ G)).homologyMap_eq n

/-- **Properly homotopic maps agree on compactly supported singular cohomology.**
If a homotopy $H:I\times X\to Y$ has compact inverse images of compact sets as a map of the
whole cylinder, its endpoints induce the same homomorphism $H_c^n(Y;G)\to H_c^n(X;G)$.
For a target support $K$, both stage maps agree after enlarging their source supports to the
projection of $H^{-1}K$. Identity and composition then give invariance under proper homotopy
equivalences. Properness of each individual time slice is not the whole-cylinder hypothesis.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, pp. 244–245, and §3.H, pp. 334–335. -/
theorem pullback_homotopy (H : TopCat.Homotopy f g)
    (hH : ∀ K : Compacts Y, IsCompact (H ⁻¹' (K : Set Y))) :
    pullback G n f (start_preimage H hH) = pullback G n g (end_preimage H hH) := by
  apply colimit.hom_ext; intro K
  have h (t : unitInterval) (x : X) (hx : H (t, x) ∈ K) := (mem_track H hH K x).mpr ⟨t, hx⟩
  rw [fromStage_bound G n f _ K (track H hH K) (fun x hx => h 0 x (by simpa using hx)),
    fromStage_bound G n g _ K (track H hH K) (fun x hx => h 1 x (by simpa using hx)),
    pullAt_homotopy G n H K (track H hH K) h]

/-- **A proper homotopy equivalence induces an isomorphism with compact supports.**
Let $f:X\to Y$ and $g:Y\to X$ pull compact sets back to compact sets. Suppose their two
composites are homotopic to the respective identities through homotopies with the same
compact-preimage property on the whole cylinders. The pullbacks by $f$ and $g$ are inverse
isomorphisms on compactly supported singular cohomology, in every degree and with every
abelian coefficient group.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, pp. 334–335, using the induced maps of §3.3, pp. 244–245. -/
def equivalence (f : X ⟶ Y) (g : Y ⟶ X)
    (hf : ∀ K : Compacts Y, IsCompact (f ⁻¹' (K : Set Y)))
    (hg : ∀ K : Compacts X, IsCompact (g ⁻¹' (K : Set X)))
    (H : TopCat.Homotopy (f ≫ g) (𝟙 X)) (J : TopCat.Homotopy (g ≫ f) (𝟙 Y))
    (hH : ∀ K : Compacts X, IsCompact (H ⁻¹' (K : Set X)))
    (hJ : ∀ K : Compacts Y, IsCompact (J ⁻¹' (K : Set Y))) :
    colimit (stages G n Y) ≅ colimit (stages G n X) where
  hom := pullback G n f hf
  inv := pullback G n g hg
  hom_inv_id := (pullback_comp G n g f hg hf).symm.trans
    ((pullback_homotopy G n J hJ).trans (pullback_id G n Y))
  inv_hom_id := (pullback_comp G n f g hf hg).symm.trans
    ((pullback_homotopy G n H hH).trans (pullback_id G n X))

end AlgebraicTopology.CompactPullback
