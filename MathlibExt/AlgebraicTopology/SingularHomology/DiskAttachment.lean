/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.TopCat.DiskAttachmentNeighborhood
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerTheory
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
import Mathlib.Analysis.Normed.Module.Connected
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.MayerVietoris
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.PairSequenceExact
import MathlibExt.Topology.Homeomorph.Set

/-!
# The relative homology map of a single disk attachment

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §2.1, Theorem 2.20, p. 119, and §2.2, Lemma 2.34(a), pp. 137–138,
  and p. 153 (coefficients). Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Set Topology
open AlgebraicTopology.OrderedTwoSetCover

namespace AlgebraicTopology.DiskAttachment

variable {d : ℕ} {X Y : TopCat.{0}} {a : TopCat.diskBoundary d ⟶ X}
  {r : X ⟶ Y} {c : TopCat.disk d ⟶ Y}
-- The usual inclusion, with the concrete topology on the bundled disk and its boundary.
lemma boundaryEmbedding (d : ℕ) : IsClosedEmbedding (TopCat.diskBoundaryInclusion.{0} d) := by
  have : T2Space (TopCat.disk.{0} d) := inferInstanceAs (T2Space (ULift _))
  exact (TopCat.diskBoundaryInclusion.{0} d).hom.continuous.isClosedEmbedding
    ((TopCat.mono_iff_injective _).mp inferInstance)

private abbrev diskSquare (d : ℕ) : IsPushout (𝟙 (TopCat.diskBoundary.{0} d))
    (TopCat.diskBoundaryInclusion d) (TopCat.diskBoundaryInclusion d) (𝟙 _) := IsPushout.of_id_fst

variable (sq : IsPushout a (TopCat.diskBoundaryInclusion d) r c)

/-- **The characteristic map between pairs for one attached disk.**
For a $d$-disk attached along its boundary to $X$ with embedded old stage in $Y$, the
characteristic map and the attaching map give a map $(D^d,S^{d-1})\to(Y,X)$. In dimension
zero the boundary of the disk is empty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, pp. 5–7 (attaching and characteristic maps), and §2.2,
pp. 140–141 (characteristic maps of pairs). -/
abbrev pairMap (hr : IsEmbedding r) :
    TopPair.of (TopCat.diskBoundaryInclusion d) (boundaryEmbedding d).isEmbedding ⟶
      TopPair.of r hr :=
  TopPair.ofHom c a sq.w

private def cover (hr : IsClosed (range r)) : OrderedTwoSetCover.{0} where
  X := Y
  left := neighborhood sq
  right := (range r)ᶜ
  interior_cover := by
    rw [(isOpen_neighborhood sq).interior_eq, hr.isOpen_compl.interior_eq]
    intro x _; by_cases hx : x ∈ range r
    · obtain ⟨y, rfl⟩ := hx; exact Or.inl (old_mem_neighborhood sq y)
    · exact Or.inr hx

private abbrev diskCover (d : ℕ) := cover (diskSquare d) (boundaryEmbedding d).isClosed_range

private def thick (hr : IsClosedEmbedding r) : TopPair.of r hr.isEmbedding ⟶
    spaceLeftPairFunctor.obj (cover sq hr.isClosed_range) := TopPair.ofHom (𝟙 Y)
  (TopCat.ofHom (oldInclusion sq)) rfl

private def coverMap (hr : IsClosed (range r)) : diskCover d ⟶ cover sq hr where
  f := c
  left_maps := fun x hx => (disk_mem_neighborhood sq x).mpr
    ((disk_mem_neighborhood (diskSquare d) x).mp hx)
  right_maps := fun x hx => by
    change x ∈ c ⁻¹' (range r)ᶜ
    rw [TopCat.preimage_compl_range_of_isPushout sq]; exact hx

private lemma right_isIso (hr : IsClosed (range r)) :
    IsIso (rightInterPairFunctor.map (coverMap sq hr)) := by
  let U := (range r)ᶜ
  let V := (range (TopCat.diskBoundaryInclusion d))ᶜ
  have eq : V = c ⁻¹' U := (TopCat.preimage_compl_range_of_isPushout sq).symm
  let e : V ≃ₜ U := (Homeomorph.setCongr eq).trans
    ((TopCat.isHomeomorph_restrictPreimage_compl_range_of_isPushout sq hr).homeomorph _)
  have hem (x : V) : (e x).val = c x.val := rfl
  let b := e.inter (s := neighborhood (diskSquare d)) (u := neighborhood sq) (fun x => by
    rw [hem]
    exact (disk_mem_neighborhood (diskSquare d) x.val).trans (disk_mem_neighborhood sq x.val).symm)
  let iso : rightInterPairFunctor.obj (diskCover d) ≅ rightInterPairFunctor.obj (cover sq hr) :=
    MorphismProperty.Arrow.isoMk (TopCat.isoOfHomeo b) (TopCat.isoOfHomeo e) (by ext; rfl)
  have h : rightInterPairFunctor.map (coverMap sq hr) = iso.hom := by ext <;> rfl
  rw [h]; infer_instance

private lemma commuting (hr : IsClosedEmbedding r) :
    thick (diskSquare d) (boundaryEmbedding d) ≫
        spaceLeftPairFunctor.map (coverMap sq hr.isClosed_range) =
      pairMap sq hr.isEmbedding ≫ thick sq hr := by
  ext x
  · apply Subtype.ext; exact (ConcreteCategory.congr_hom sq.w x).symm
  · rfl

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
  (E : TopPair.HomologyTheoryData.{0} C) [E.IsExact] [E.IsHomotopyInvariant] (n : ℤ)

private lemma thick_iso (hr : IsClosedEmbedding r) : IsIso ((E.Hₚ n).map (thick sq hr)) := by
  have hs (k : ℤ) : IsIso ((E.H k).map (TopPair.Hom.snd (thick sq hr))) := by
    change IsIso ((E.H k).map (TopCat.ofHom (oldInclusion sq)))
    rw [← oldEquiv_toFun sq hr.isEmbedding]
    exact (E.absoluteIsoOfHomotopyEquiv (X := X) (Y := TopCat.of (neighborhood sq))
      (oldEquiv sq hr.isEmbedding) k).isIso_hom
  have hf (k : ℤ) : IsIso ((E.H k).map (TopPair.Hom.fst (thick sq hr))) := by
    change IsIso ((E.H k).map (𝟙 Y)); infer_instance
  exact TopPair.HomologyTheoryData.IsExact.isIso_relativeMap_of_isIso_absoluteMaps E n _

/-- **Excision for the characteristic map of one disk attachment.**
Suppose a single $d$-disk is attached to $X$ by any continuous boundary map, with resulting
space $Y$ and embedded old stage. For every exact, homotopy-invariant, excisive
homology theory of pairs with values in an abelian category, the characteristic map induces
an isomorphism from the homology of the disk relative to its boundary to that of $Y$ relative
to $X$, in every integer degree. The boundary map used in attaching need not be injective.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.1, Theorem 2.20, p. 119, and §2.2, Lemma 2.34(a), pp. 137–138,
for integral excision and the integral cellular computation. The single-attachment comparison
for an abstract homology theory is derived here. -/
theorem isIso_characteristic [E.IsExcisive] (emb : IsEmbedding r) :
    IsIso ((E.Hₚ n).map (pairMap sq emb)) := by
  let hr : IsClosedEmbedding r := ⟨emb, isClosed_oldStage sq⟩
  let t := thick sq hr
  let b := thick (diskSquare d) (boundaryEmbedding d)
  let f := pairMap sq hr.isEmbedding
  let g := spaceLeftPairFunctor.map (coverMap sq hr.isClosed_range)
  have hi := right_isIso sq hr.isClosed_range
  have hg : IsIso ((E.Hₚ n).map g) :=
    (TopPair.HomologyTheoryData.IsExcisive.isIso_map_spaceLeftPairFunctor_map_iff E n _).mp
      inferInstance
  have hb : IsIso ((E.Hₚ n).map b) := thick_iso (diskSquare d) E n (boundaryEmbedding d)
  have ht : IsIso ((E.Hₚ n).map t) := thick_iso sq E n hr
  have he : f ≫ t = b ≫ g := (commuting sq hr).symm
  have : IsIso ((E.Hₚ n).map f ≫ (E.Hₚ n).map t) := by
    rw [← Functor.map_comp, he, Functor.map_comp]; infer_instance
  exact IsIso.of_isIso_comp_right ((E.Hₚ n).map f) ((E.Hₚ n).map t)

/-- **Relative singular homology is carried by the attached disk.**
For any abelian coefficient group $G$ and $k\ge0$, attaching one $d$-disk to a space $X$
embedded in $Y$ makes the characteristic map
$H_k(D^d,S^{d-1};G)\to H_k(Y,X;G)$ an isomorphism. At $d=0$ the source is the homology
of a point relative to the empty subspace.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Lemma 2.34(a), pp. 137–138, and p. 153 for coefficients.
The assertion about the actual map for an arbitrary old space is derived here. -/
theorem isIso_singular_characteristic (hr : IsEmbedding r) (G : AddCommGrpCat.{0}) (k : ℕ) :
    IsIso ((relativeSingularHomologyFunctor AddCommGrpCat.{0} G k).map (pairMap sq hr)) :=
  (NatIso.isIso_map_iff (relativeSingularHomologyNatToIntIso _ G k) _).mp
    (isIso_characteristic sq (singularHomologyIntData AddCommGrpCat.{0} G) k hr)

include sq in
/-- **Changing coefficients in the characteristic disk isomorphism.**
For a single disk attached to an embedded old stage and fixed degree $k\ge0$, the
characteristic map gives a natural isomorphism between relative singular homology of the
disk pair and relative singular homology of the attachment pair, as functors of the abelian
coefficient group. The forward components are induced by the given characteristic map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, p. 141, for the characteristic map on the cellular summand,
and pp. 153–154 for coefficients and naturality. The functorial isomorphism is derived here. -/
def coefficientIso (hr : IsEmbedding r) (k : ℕ) :
    let F := relativeSingularHomologyCoefficientFunctor (C := AddCommGrpCat.{0}) k
    F ⋙ (evaluation TopPair.{0} AddCommGrpCat.{0}).obj
      (TopPair.of (TopCat.diskBoundaryInclusion d) (boundaryEmbedding d).isEmbedding) ≅
    F ⋙ (evaluation TopPair.{0} AddCommGrpCat.{0}).obj (TopPair.of r hr) := by
  let F := relativeSingularHomologyCoefficientFunctor (C := AddCommGrpCat.{0}) k
  let f := pairMap sq hr
  let comp (G : AddCommGrpCat.{0}) := (relativeSingularHomologyFunctor _ G k).map f
  refine NatIso.ofComponents (fun G => @asIso _ _ _ _ (comp G)
    (isIso_singular_characteristic sq hr G k)) (fun {G G'} g => ?_)
  exact ((F.map g).naturality f).symm

lemma coefficientIso_hom_app (hr : IsEmbedding r) (G : AddCommGrpCat.{0}) (k : ℕ) :
    (coefficientIso sq hr k).hom.app G =
      (relativeSingularHomologyFunctor _ G k).map (pairMap sq hr) := by rfl

/-- **The relative boundary in characteristic disk coordinates.**
Consider one attached disk with attaching map $a$ to an embedded old stage $X$. Under the
characteristic isomorphism, taking the relative boundary in $H_k(X;G)$ is the same as first
taking the disk-pair boundary and then applying $a_*$, for each $k\ge0$ and abelian group
$G$. Thus the formula uses the attaching map with no choice of orientation or generator.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, pp. 140–141, for the characteristic and attaching maps in the
cellular boundary diagram, and p. 153 for coefficients. The all-degree identity uses
naturality of the relative boundary. -/
theorem coefficientIso_boundary (hr : IsEmbedding r) (G : AddCommGrpCat.{0}) (k : ℕ) :
    (coefficientIso sq hr (k + 1)).hom.app G ≫
        (relativeSingularBoundary _ G k).app (TopPair.of r hr) =
      (relativeSingularBoundary _ G k).app
          (TopPair.of (TopCat.diskBoundaryInclusion d) (boundaryEmbedding d).isEmbedding) ≫
        ((singularHomologyFunctor _ k).obj G).map a :=
  (relativeSingularBoundary _ G k).naturality (pairMap sq hr)

private lemma contractibleDisk (m : ℕ) : ContractibleSpace (TopCat.disk.{0} m) := by
  let V := EuclideanSpace ℝ (Fin m)
  have : ContractibleSpace (Metric.closedBall (0 : V) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  exact (Homeomorph.ulift (X := ↥(Metric.closedBall (0 : V) 1))).contractibleSpace

/-- **The reduced attaching-sphere coordinate on relative homology.**
If a single disk is attached along $a$ to an embedded old stage $X$ in $Y$, there is an
isomorphism from $H_{k+1}(Y,X;G)$ to the reduced $k$th homology of the attaching sphere.
It first recovers the disk-pair class by inverting the characteristic map, then uses the
relative boundary of the contractible disk. It does not choose a generator of the sphere.
The statement includes the empty attaching sphere at disk dimension zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.1, Example 2.17, p. 118, for the integral disk boundary shift,
and §2.2, pp. 140–141, 153, for the characteristic summand and coefficients. The all-degree
coordinate for an arbitrary old stage is derived here. -/
def sphereBoundaryIso (hr : IsEmbedding r) (G : AddCommGrpCat.{0}) (k : ℕ) :
    (relativeSingularHomologyFunctor _ G (k + 1)).obj (TopPair.of r hr) ≅
      reducedSingularHomology _ G k (TopCat.diskBoundary d) := by
  let P := TopPair.of (TopCat.diskBoundaryInclusion d) (boundaryEmbedding d).isEmbedding
  let : ContractibleSpace P.fst := contractibleDisk d
  exact ((coefficientIso sq hr (k + 1)).app G).symm ≪≫
    relativeSingularHomologyReducedIsoOfContractibleAmbient _ G P k

/-- **The attaching-map formula in reduced sphere coordinates.**
For an embedded old stage $X$ and a single disk attachment with boundary map $a$, the
connecting map $H_{k+1}(Y,X;G)\to H_k(X;G)$ factors as the reduced sphere coordinate,
followed by inclusion of reduced into ordinary homology and then the map induced by $a$.
This retains the reduced-to-ordinary map even for a zero-sphere and $k=0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, pp. 140–141, for the characteristic-square boundary identity
in the cellular boundary formula, and p. 153 for coefficients. The explicit reduced factor
and its all-degree formulation for one attachment are derived here. -/
theorem boundary_eq (hr : IsEmbedding r) (G : AddCommGrpCat.{0}) (k : ℕ) :
    (relativeSingularBoundary _ G k).app (TopPair.of r hr) =
      (sphereBoundaryIso sq hr G k).hom ≫ (reducedSingularHomologyι _ G k).app
        (TopCat.diskBoundary d) ≫ ((singularHomologyFunctor _ k).obj G).map a := by
  let P := TopPair.of (TopCat.diskBoundaryInclusion d) (boundaryEmbedding d).isEmbedding
  let : ContractibleSpace P.fst := contractibleDisk d
  let e : (relativeSingularHomologyFunctor _ G (k + 1)).obj P ≅
      (relativeSingularHomologyFunctor _ G (k + 1)).obj (TopPair.of r hr) :=
    (coefficientIso sq hr (k + 1)).app G
  let f := relativeSingularHomologyReducedIsoOfContractibleAmbient _ G P k
  let g := ((singularHomologyFunctor _ k).obj G).map a
  change _ = (e.inv ≫ f.hom) ≫ _ ≫ g
  let j := (reducedSingularHomologyι _ G k).app P.snd
  have h : f.hom ≫ j = (relativeSingularBoundary _ G k).app P :=
    relativeSingularHomologyReducedIsoOfContractibleAmbient_hom_ι _ G P k
  refine Eq.trans ((Iso.eq_inv_comp e).mpr (coefficientIso_boundary sq hr G k)) ?_
  refine Eq.trans (congrArg (fun z => e.inv ≫ z ≫ g) h.symm) ?_
  exact (congrArg (e.inv ≫ ·) (Category.assoc f.hom j g)).trans (Category.assoc _ _ _).symm

end AlgebraicTopology.DiskAttachment
