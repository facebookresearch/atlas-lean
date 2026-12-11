/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ProjectiveSpace.CellAttachment
public import MathlibExt.Topology.Sphere.PointedDiskQuotient
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
public import Mathlib.Topology.Category.TopCat.Limits.Basic
import MathlibExt.CategoryTheory.Limits.Types.PushoutOutsideRange

/-!
# Pointed quotients in the complex projective filtration

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Example 0.6, pp. 6–7, and §2.2, Lemma 2.34(a) and its proof,
  pp. 137–138. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits ZeroObject Set AlgebraicTopology PointedDiskQuotient
open scoped LinearAlgebra.Projectivization

namespace Projectivization.FiltrationQuotient

private abbrev toPt (X : TopCat.{0}) := TopCat.isTerminalPUnit.from X

-- Lines in n coordinates: the ambient projective space is CP^(n-1) if n > 0 and empty if n=0.
local notation "lines(" n ")" => TopCat.of (ℙ ℂ (Fin n → ℂ))
local notation "incl(" n ")" => TopCat.ofHom (CellAttachment.skeletonInclusion n)

/-- **Pointed layer of the complex projective filtration.**
For $n>0$ the $n$th layer collapses the standard hyperplane of complex projective $n$-space
to one point. In every dimension it is the pushout of the inclusion of lines in the first
$n$ coordinates along the map to a point. Thus the bottom layer is a point with a disjoint
basepoint, not a one-point space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, for the standard filtration and §2.2, p. 137,
for the successive skeletal quotients. The pointed convention for the empty hyperplane is ours. -/
abbrev layer (n : ℕ) : TopCat.{0} := pushout (TopCat.isTerminalPUnit.from lines(n)) incl(n)

abbrev point (n : ℕ) : TopCat.of PUnit.{1} ⟶ layer n := pushout.inl _ _
abbrev project (n : ℕ) : lines(n + 1) ⟶ layer n := pushout.inr _ _

lemma project_inclusion (n : ℕ) : incl(n) ≫ project n = TopCat.isTerminalPUnit.from lines(n) ≫
    point n := pushout.condition.symm

variable {n : ℕ} {a : TopCat.diskBoundary.{0} (2 * n) ⟶ lines(n)}
  {c : TopCat.disk.{0} (2 * n) ⟶ lines(n + 1)}

private lemma pasted (h : IsPushout a (TopCat.diskBoundaryInclusion (2 * n)) incl(n) c) :
    IsPushout (toPt (TopCat.diskBoundary (2 * n))) (TopCat.diskBoundaryInclusion (2 * n))
      (point n) (c ≫ project n) := by
  have e : a ≫ toPt lines(n) = toPt _ := TopCat.isTerminalPUnit.hom_ext _ _
  exact e ▸ h.paste_horiz (IsPushout.of_hasPushout (toPt lines(n)) incl(n))

/-- **Sphere coordinate for a projective filtration layer.**
For a characteristic disk exhibiting the standard attachment of the top cell of complex
projective $n$-space, the quotient by the preceding stage, with its basepoint, is homeomorphic
to the $2n$-sphere. The coordinate is determined by the characteristic disk and the chosen
disk-to-sphere projection. This includes the two-point bottom layer.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, and proof of Lemma 2.34(a), p. 137, for the
single-cell skeletal quotient. The coordinate on the pointed pushout is constructed here. -/
def sphereIsoOfAttachment (h : IsPushout a (TopCat.diskBoundaryInclusion (2 * n)) incl(n) c) :
    layer n ≅ TopCat.sphere.{0} (2 * n) :=
  (pasted h).isoIsPushout _ _ (diskSquare (2 * n))

/-- **The characteristic disk in the sphere coordinate.**
In the sphere coordinate for the pointed complex projective filtration quotient, the
basepoint goes to the north pole and the composite from the characteristic disk is the
disk projection. In particular the entire preceding projective stage goes to the north pole.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, and §2.2, p. 137, for the identification on
cell representatives. The pole normalization is specified here. -/
theorem sphereIsoOfAttachment_legs
    (h : IsPushout a (TopCat.diskBoundaryInclusion (2 * n)) incl(n) c) :
    point n ≫ (sphereIsoOfAttachment h).hom = TopCat.const (ULift.up (northPt (2 * n))) ∧
      (c ≫ project n) ≫ (sphereIsoOfAttachment h).hom = diskProjection (2 * n) :=
  ⟨IsPushout.inl_isoIsPushout_hom _ _ (pasted h) (diskSquare _),
    IsPushout.inr_isoIsPushout_hom _ _ (pasted h) (diskSquare _)⟩

private abbrev forgetSquare (n : ℕ) := (forget TopCat.{0}).map_isPushout
  (IsPushout.of_hasPushout (toPt lines(n)) incl(n))

private lemma pointFiber (n : ℕ) (x : lines(n + 1)) : project n x = point n PUnit.unit ↔
    x ∈ Set.range (CellAttachment.skeletonInclusion n) := by
  constructor
  · contrapose!; intro hx
    exact Ne.symm (Types.pushoutCocone_inl_ne_inr_of_notMem_range_of_isColimit
      (forgetSquare n).isColimit (z := PUnit.unit) (x := x) hx)
  · rintro ⟨y, rfl⟩; exact ConcreteCategory.congr_hom (project_inclusion n) y

private lemma inHyperplane {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    mk ℂ v hv ∈ Set.range (CellAttachment.skeletonInclusion n) ↔ v (Fin.last n) = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    induction p using Projectivization.ind with
    | h w hw =>
      rw [CellAttachment.skeletonInclusion_mk] at hp
      obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp hp.symm
      rw [← ht]; simp
  · intro h
    have he : Fin.snoc (Fin.init v) 0 = v := h ▸ Fin.snoc_init_self v
    have hi : Fin.init v ≠ 0 := by
      intro hz; apply hv; ext i; cases i using Fin.lastCases
      · exact h
      · exact congrFun hz _
    refine ⟨mk ℂ (Fin.init v) hi, ?_⟩
    rw [CellAttachment.skeletonInclusion_mk]
    exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, (one_smul _ _).trans he.symm⟩

/-- **The basepoint fiber is the projective hyperplane.**
A line in complex $(n+1)$-space goes to the basepoint of the pointed filtration quotient
exactly when its last homogeneous coordinate is zero. This criterion applies also for
$n=0$: no line of complex one-space goes to the adjoined point.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, for the hyperplane in homogeneous coordinates;
the fiber statement in the pointed pushout, including the empty case, is derived here. -/
theorem project_mk_eq_point_iff {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    project n (mk ℂ v hv) = point n PUnit.unit ↔ v (Fin.last n) = 0 :=
  (pointFiber n _).trans (inHyperplane v hv)

/-- **Fibers of the complex projective filtration projection.**
Two lines have the same image in the pointed quotient exactly when the lines coincide or
both lie in the preceding projective hyperplane. In particular no two different points of
the affine cell are identified.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, for the filtration, and Chapter 0, p. 8, for
collapse of a subcomplex. The fiber criterion also includes the pointed bottom stage. -/
theorem project_eq_iff {n : ℕ} (x y : lines(n + 1)) : project n x = project n y ↔
    x = y ∨ x ∈ Set.range (CellAttachment.skeletonInclusion n) ∧
      y ∈ Set.range (CellAttachment.skeletonInclusion n) := by
  constructor
  · intro he
    by_cases hx : x ∈ Set.range (CellAttachment.skeletonInclusion n)
    · exact Or.inr ⟨hx, (pointFiber n y).mp (he.symm.trans ((pointFiber n x).mpr hx))⟩
    · exact Or.inl (Types.pushoutCocone_inr_eq_inr_of_notMem_range_of_isColimit
        (forgetSquare n).isColimit (x := x) (y := y) hx he)
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact ((pointFiber n x).mpr hx).trans ((pointFiber n y).mpr hy).symm

/-- **The pointed projective filtration quotient is an even-dimensional sphere.**
For every $n\ge0$, the pointed quotient of the standard inclusion of lines in complex
$n$-space into the lines in complex $(n+1)$-space is homeomorphic to the $2n$-sphere.
The added basepoint goes to the north pole. The sphere coordinate uses a choice of
characteristic disk; it need not prescribe an orientation for that disk.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, and §2.2, proof of Lemma 2.34(a), p. 137.
The basepoint normalization and the pointed zero-dimensional case are supplied here. -/
def layerSphereIso (n : ℕ) : layer n ≅ TopCat.sphere.{0} (2 * n) :=
  let ha := CellAttachment.exists_isPushout_diskBoundaryInclusion n
  sphereIsoOfAttachment ha.choose_spec.choose_spec

lemma layerSphereIso_point (n : ℕ) : point n ≫ (layerSphereIso n).hom =
    TopCat.const (ULift.up (northPt (2 * n))) :=
  let ha := CellAttachment.exists_isPushout_diskBoundaryInclusion n
  (sphereIsoOfAttachment_legs ha.choose_spec.choose_spec).1

/-- **When projection from projective space is a quotient map.**
The projection from complex projective $n$-space onto its pointed filtration layer is a
topological quotient map if and only if $n$ is positive. When $n=0$ even surjectivity fails:
the new basepoint has no preimage.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, for the projective attachments, and Chapter 0,
p. 8, for the quotient topology. The equivalence for the pointed layers is derived here. -/
theorem isQuotientMap_project_iff (n : ℕ) : Topology.IsQuotientMap (project n) ↔ 0 < n := by
  constructor
  · intro h; by_contra! hn; obtain rfl : n = 0 := by omega
    obtain ⟨x, hx⟩ := h.surjective (point 0 PUnit.unit)
    obtain ⟨p, _⟩ := (pointFiber 0 x).mp hx
    exact p.rep_ne_zero (Subsingleton.elim ..)
  · intro hn
    have : T2Space (TopCat.sphere.{0} (2 * n)) := inferInstanceAs (T2Space (ULift _))
    have : T2Space (layer n) := (TopCat.homeoOfIso (layerSphereIso n)).isEmbedding.t2Space
    have : CompactSpace lines(n + 1) := inferInstanceAs (CompactSpace (ℙ ℂ (Fin (n + 1) → ℂ)))
    apply Topology.IsQuotientMap.of_surjective_continuous _ (project n).hom.continuous
    intro z
    rcases Types.eq_or_eq_of_isPushout (forgetSquare n) z with ⟨p, rfl⟩ | ⟨x, hx⟩
    · let i : Fin n := ⟨0, hn⟩
      have h₁ : (fun _ : Fin n => (1 : ℂ)) ≠ 0 := fun e => one_ne_zero (congrFun e i)
      let x := mk ℂ _ h₁
      exact ⟨CellAttachment.skeletonInclusion n x,
        ConcreteCategory.congr_hom (project_inclusion n) x⟩
    · exact ⟨x, hx⟩

/-- **The top homology coordinate is natural in the coefficients.**
Fix the sphere coordinate of the pointed $n$th projective layer. Its reduced singular
homology in degree $2n$, as a functor of the abelian coefficient group, is naturally
isomorphic to the identity. Changing coefficients therefore acts on this coordinate by the
original coefficient homomorphism. No complex orientation is specified by this construction.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, and §2.2, pp. 137–138 and 153–154, for the
single-cell computation and coefficients. The functorial coordinate for this layer is derived here.
-/
def topHomologyNatIso (n : ℕ) : reducedSingularHomologyCoefficientFunctor AddCommGrpCat.{0}
    (2 * n) ⋙ (evaluation TopCat.{0} AddCommGrpCat.{0}).obj (layer n) ≅ 𝟭 AddCommGrpCat.{0} :=
  Functor.isoWhiskerLeft _ ((evaluation TopCat.{0} AddCommGrpCat.{0}).mapIso (layerSphereIso n)) ≪≫
    reducedSphereHomologyCoefficientNatIso (2 * n)

/-- **Reduced homology of a complex projective filtration layer.**
For every $n\ge0$ and every abelian group $G$, the pointed quotient of complex projective
$n$-space by its preceding stage has reduced singular homology $G$ in degree $2n$ and zero
in every other nonnegative degree. For $n=0$ this is reduced homology of two points.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, and §2.2, Lemma 2.34(a), pp. 137–138, for the
integral cellular groups; pp. 153–154 extend cellular homology to abelian coefficients.
The pointed bottom layer is included here. -/
def homologyIso (n k : ℕ) (G : AddCommGrpCat.{0}) :
    reducedSingularHomology AddCommGrpCat.{0} G k (layer n) ≅ (if k = 2 * n then G else 0) := by
  split_ifs with h
  · subst k; exact (topHomologyNatIso n).app G
  · exact (reducedSingularHomologyFunctor AddCommGrpCat.{0} G k).mapIso (layerSphereIso n) ≪≫
      (isZero_reducedSphereHomology_of_ne G _ _ h).isoZero

end Projectivization.FiltrationQuotient
