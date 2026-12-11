/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Relative homology of successive simplicial skeleta

Mathlib numbers skeleta by the first excluded dimension. The pair in degree `n` therefore
has `X.skeleton (n + 1)` upstairs and `X.skeleton n` downstairs, including the empty lower
skeleton in degree zero. The relative homology of each pair is concentrated in its cell degree.
With the connecting maps followed by relativization as differentials, these groups form a
chain complex isomorphic to normalized chains. No singular-chain comparison is used.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  Lemma 2.34, pp. 137–138, and Theorem 2.35, pp. 139–140. Page numbers here are those of
  that edition. Hatcher treats CW complexes; the results here concern simplicial sets.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex Preadditive
open scoped Simplicial

universe u v w

namespace SSet

variable (X : SSet.{u})

/-- **Successive skeleta of a simplicial set as a pair.** For $n\ge0$, take the inclusion
of the $(n-1)$-skeleton into the $n$-skeleton of a simplicial set $X$, using the empty
subcomplex for the lower term when $n=0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Lemma 2.34(a), p. 137, for the pairs of CW skeleta. The simplicial-set
formulation is derived here. -/
abbrev skeletalPair (n : ℕ) : SSetPair.{u} :=
  SSetPair.of (Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ n)))

private abbrev layer (n : ℕ) : SSet.{u} := X.skeleton n

private theorem dimSk (n : ℕ) : (X.layer n).HasDimensionLT n where
  degenerate_eq_top k hk := by
    ext x
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    apply ((X.layer n).mem_degenerate_iff_notMem_nonDegenerate x).mpr
    intro hx
    have h := ((X.skeleton n).mem_nonDegenerate_iff x).mp hx
    exact hk.not_gt ((X.mem_skeleton_obj_iff_of_nonDegenerate ⟨x.val, h⟩ n).mp x.property)

private theorem lower_iff {n : ℕ} (x : X _⦋n⦌) :
    x ∈ (X.skeleton n).obj _ ↔ x ∈ X.degenerate n := by
  refine ⟨fun hx => (X.mem_degenerate_iff_notMem_nonDegenerate x).mpr (fun h =>
    (Nat.lt_irrefl n) ((X.mem_skeleton_obj_iff_of_nonDegenerate ⟨x, h⟩ n).mp hx)), ?_⟩
  intro hx
  obtain ⟨m, hm, f, _, y, rfl⟩ := (X.mem_degenerate_iff x).mp hx
  exact (X.skeleton n).map f.op (X.mem_skeleton y hm)

private abbrev inc (n k : ℕ) := (X.skeletalPair n).hom.app (op ⦋k⦌)
private abbrev idx (n k : ℕ) := (Set.range (X.inc n k))ᶜ

private def cells (n : ℕ) : X.idx n n ≃ X.nonDegenerate n where
  toFun a := ⟨a.val.val, fun h => a.property ⟨⟨_, (X.lower_iff _).mpr h⟩, rfl⟩⟩
  invFun a := ⟨⟨a.val, X.mem_skeleton a.val⟩, fun ⟨y, hy⟩ =>
    a.property ((X.lower_iff _).mp (show a.val ∈ (X.skeleton n).obj _ from
      (congrArg Subtype.val hy) ▸ y.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Chains
variable {C : Type w} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

private abbrev K (n : ℕ) := (X.skeletalPair n).chainComplex R
private abbrev π (n : ℕ) : (X.layer (n + 1)).chainComplex R ⟶ X.K R n :=
  (X.skeletalPair n).chainComplexπ R
private abbrev normalized := X.normalizedChainComplex R

private def coords (n k : ℕ) : (X.K R n).X k ≅ ∐ fun _ : X.idx n k => R :=
  ((X.skeletalPair n).isColimitCokernelCoforkChainComplexX R k).coconePointUniqueUpToIso
    (isColimitSigmaConstCokernelCofork R (X.inc n k))

private lemma quot_coords (n k : ℕ) : (X.π R n).f k ≫ (X.coords R n k).hom =
    (sigmaConstCokernelCofork R (X.inc n k)).π :=
  ((X.skeletalPair n).isColimitCokernelCoforkChainComplexX R k).comp_coconePointUniqueUpToIso_hom
    (isColimitSigmaConstCokernelCofork R (X.inc n k)) WalkingParallelPair.one

private def fromCoproduct (n : ℕ) : (∐ fun _ : X.nonDegenerate n => R) ≅ (X.normalized R).X n :=
  IsColimit.coconePointUniqueUpToIso (t := X.cofanNormalizedChainComplex R n)
    (coproductIsCoproduct _) (X.isColimitCofanNormalizedChainComplex R n)

private lemma fromCoproduct_ι (n : ℕ) (a : X.nonDegenerate n) :
    Sigma.ι _ a ≫ (X.fromCoproduct R n).hom = X.ιNormalizedChainComplex a.val :=
  (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom
    (X.isColimitCofanNormalizedChainComplex R n) (Discrete.mk a)

/-- **Relative chains between successive skeleta have the nondegenerate simplices as summands.**
For a simplicial set $X$, a coefficient object $R$ in a preadditive category admitting the
coproducts for chains, and $n\ge0$, the degree-$n$ relative chains of the $n$-skeleton modulo
the $(n-1)$-skeleton are isomorphic to the normalized degree-$n$ chains of $X$. Under this
identification the image of each simplex in relative chains is its normalized summand if
nondegenerate, and zero if degenerate.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Lemma 2.34(a), pp. 137–138, for the integral relative homology basis
of a CW skeletal pair. The simplicial chain identification for coefficient objects is derived
here. -/
def skeletalTopChainIso (n : ℕ) : ((X.skeletalPair n).chainComplex R).X n ≅
    (X.normalizedChainComplex R).X n :=
  X.coords R n n ≪≫ Sigma.reindex (X.cells n) (fun _ => R) ≪≫ X.fromCoproduct R n

theorem skeletalTopChainIso_ι (n : ℕ) (x : (X.skeleton (n + 1) : SSet) _⦋n⦌) :
    (X.skeleton (n + 1) : SSet).ιChainComplex x ≫ ((X.skeletalPair n).chainComplexπ R).f n ≫
        (X.skeletalTopChainIso R n).hom = X.ιNormalizedChainComplex x.val := by
  let f := X.inc n n
  change _ ≫ (X.π R n).f n ≫ (X.coords R n n).hom ≫ _ ≫ _ = _
  erw [← Category.assoc ((X.π R n).f n), quot_coords, ← Category.assoc]
  by_cases h : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := h
    erw [ι_sigmaConstCokernelCofork_π_eq_zero, zero_comp, X.ιNormalizedChainComplex_eq_zero _
      ((X.lower_iff _).mp y.property)]
  · let a : X.idx n n := ⟨x, h⟩
    erw [ι_sigmaConstCokernelCofork_π R f x h, ← Category.assoc]
    exact (congrArg (· ≫ (X.fromCoproduct R n).hom)
      (Sigma.ι_reindex_hom (X.cells n) (fun _ => R) a)).trans (X.fromCoproduct_ι R n _)

private lemma term_zero_of_onto (P : SSetPair.{u}) (k : ℕ)
    (h : Function.Surjective (P.hom.app (op ⦋k⦌))) : IsZero ((P.chainComplex R).X k) := by
  let f := P.hom.app (op ⦋k⦌)
  have : IsIso f := (isIso_iff_bijective f).mpr ⟨(mono_iff_injective f).mp inferInstance, h⟩
  have : Epi ((SSet.chainComplexMap P.hom R).f k) :=
    inferInstanceAs (Epi ((sigmaConst.obj R).map f))
  exact CokernelCofork.IsColimit.isZero_of_epi (P.isColimitCokernelCoforkChainComplexX R k)

private theorem term_zero {n k : ℕ} (hk : k < n) : IsZero ((X.K R n).X k) :=
  term_zero_of_onto R (X.skeletalPair n) k (fun x => ⟨⟨_, X.mem_skeleton x.val hk⟩, rfl⟩)

private def normMap (n : ℕ) : (X.layer (n + 1)).chainComplex R ⟶ X.normalized R :=
  SSet.chainComplexMap (X.skeleton (n + 1)).ι R ≫ X.toNormalizedChainComplex R

private lemma top_compare (n : ℕ) :
    (X.π R n).f n ≫ (X.skeletalTopChainIso R n).hom = (X.normMap R n).f n := by
  apply (X.layer (n + 1)).chainComplex_hom_ext
  intro x
  exact (X.skeletalTopChainIso_ι R n x).trans (by
    change _ = _ ≫ (SSet.chainComplexMap _ R).f n ≫ (X.toNormalizedChainComplex R).f n
    erw [← Category.assoc, ι_chainComplexMap_f, ιChainComplex_toNormalizedChainComplex_f]
    rfl)

private lemma incoming_zero (n : ℕ) : (X.K R n).d (n + 1) n = 0 := by
  have := X.dimSk (n + 1)
  let j := SSet.normalizedChainComplexMap (X.skeleton (n + 1)).ι R
  have w := toNormalizedChainComplex_normalizedChainComplexMap (X.skeleton (n + 1)).ι R
  have h : (X.normMap R n).f (n + 1) = 0 := by
    change (SSet.chainComplexMap _ R ≫ X.toNormalizedChainComplex R).f _ = _
    rw [← w]; change _ ≫ j.f _ = _
    have hz := (X.layer (n + 1)).isZero_normalizedChainComplex_X_of_hasDimensionLT R (n + 1) (n + 1)
    rw [hz.eq_zero_of_src (j.f (n + 1)), comp_zero]
  apply (cancel_mono (X.skeletalTopChainIso R n).hom).mp
  have : Epi ((X.π R n).f (n + 1)) :=
    inferInstanceAs (Epi (((X.skeletalPair n).chainComplexπ R).f _))
  apply (cancel_epi ((X.π R n).f (n + 1))).mp
  erw [zero_comp, comp_zero, ← Category.assoc, (X.π R n).comm, Category.assoc, top_compare,
    ← (X.normMap R n).comm, h, zero_comp]

private lemma outgoing_zero (n : ℕ) : (X.K R n).d n ((ComplexShape.down ℕ).next n) = 0 := by
  cases n with
  | zero => exact (X.K R 0).shape _ _ (by simp)
  | succ n =>
    rw [show (ComplexShape.down ℕ).next (n + 1) = n by simp]
    exact (X.term_zero R (Nat.lt_succ_self n)).eq_zero_of_tgt _

end Chains

variable {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (R : C)

/-- **Top relative homology between successive skeleta is normalized chains.** For a simplicial
set $X$, $n\ge0$, and an object $R$ of an abelian category with the required coproducts, the
relative degree-$n$ simplicial homology of the $n$-skeleton modulo the $(n-1)$-skeleton is
canonically isomorphic to the coproduct of copies of $R$ indexed by nondegenerate $n$-simplices.
The lower skeleton is empty for $n=0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Lemma 2.34(a), pp. 137–138, for the integral homology of CW skeleta.
The simplicial-set result with general coefficient objects is derived here. -/
def skeletalTopHomologyIso (n : ℕ) : (X.skeletalPair n).homology R n ≅
    (X.normalizedChainComplex R).X n :=
  ((X.K R n).isoHomologyπ (n + 1) n (by simp) (X.incoming_zero R n)).symm ≪≫
    (X.K R n).iCyclesIso n _ rfl (X.outgoing_zero R n) ≪≫ X.skeletalTopChainIso R n

/-- **Relative homology of successive simplicial skeleta vanishes outside the cell degree.**
Let $X$ be a simplicial set and $R$ an object of an abelian category with the coproducts
for simplicial chains. For $n,k\ge0$ with $k\ne n$, the degree-$k$ homology of the
$n$-skeleton relative to the $(n-1)$-skeleton, empty for $n=0$, is zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Lemma 2.34(a), pp. 137–138, for the integral relative homology of
CW skeleta. The simplicial-set version with coefficient objects is derived here. -/
theorem isZero_skeletalPairHomology {n k : ℕ} (h : k ≠ n) :
    IsZero ((X.skeletalPair n).homology R k) := by
  rcases lt_or_gt_of_ne h with hk | hk
  · exact (exactAt_iff_isZero_homology ..).mp (.of_isZero (X.term_zero R hk))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have := X.dimSk (n + 1)
    have := X.dimSk n
    exact ((X.skeletalPair n).homology_exact₃ R _ m).isZero_of_both_isZero
      ((X.layer (n + 1)).isZero_homology_of_hasDimensionLT R _ (n + 1) (by omega))
      ((X.layer n).isZero_homology_of_hasDimensionLT R _ n (by omega))

/-- **Homology above the dimension of a simplicial skeleton vanishes.** For a simplicial set
$X$, the $n$-skeleton has zero simplicial homology in every degree $k>n$, with coefficients
in any object of an abelian category admitting the coproducts for simplicial chains.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Lemma 2.34(b), pp. 137–138, for integral singular homology of CW
skeleta. The simplicial-set version with coefficient objects is derived here. -/
theorem isZero_skeletonHomology {n k : ℕ} (hk : n < k) :
    IsZero ((X.skeleton (n + 1) : SSet).homology R k) := by
  have := X.dimSk (n + 1)
  exact (X.layer (n + 1)).isZero_homology_of_hasDimensionLT R k (n + 1) hk

private lemma relative_zero {n k : ℕ} (hk : k < n) :
    IsZero ((X.skeleton n).pair.homology R k) :=
  (exactAt_iff_isZero_homology ..).mp (.of_isZero (term_zero_of_onto R (X.skeleton n).pair k
    (fun x => ⟨⟨x, X.mem_skeleton x hk⟩, rfl⟩)))

/-- **At the dimension of a simplicial skeleton the inclusion surjects on homology.**
For a simplicial set $X$, the inclusion of its $n$-skeleton induces an epimorphism to the
homology of $X$ in degree $k\le n$. Coefficients are any object of an abelian category
admitting the coproducts needed for simplicial chains.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Lemma 2.34(c), pp. 137–138, for integral singular homology of CW
skeleta. The epimorphism for simplicial sets with coefficient objects is derived here. -/
theorem epi_skeletonHomologyMap {k n : ℕ} (hk : k ≤ n) :
    Epi (SSet.homologyMap (X.skeleton (n + 1)).ι R k) :=
  ((X.skeleton (n + 1)).pair.homology_exact₂ R k).epi_f
    ((X.relative_zero R (Nat.lt_succ_of_le hk)).eq_zero_of_tgt _)

/-- **Below the dimension of a simplicial skeleton the inclusion preserves homology.**
For a simplicial set $X$, the inclusion of its $n$-skeleton into $X$ induces an isomorphism
on simplicial homology in every degree $k<n$. Coefficients are any object of an abelian
category admitting the coproducts needed for simplicial chains.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Lemma 2.34(c), pp. 137–138, for integral singular homology of CW
skeleta. The simplicial-set version with coefficient objects is derived here. -/
theorem isIso_skeletonHomologyMap {k n : ℕ} (hk : k < n) :
    IsIso (SSet.homologyMap (X.skeleton (n + 1)).ι R k) := by
  have := X.epi_skeletonHomologyMap R hk.le
  have : Mono (SSet.homologyMap (X.skeleton (n + 1)).ι R k) :=
    ((X.skeleton (n + 1)).pair.homology_exact₁ R (k + 1) k).mono_g
      ((X.relative_zero R (Nat.succ_lt_succ hk)).eq_zero_of_src _)
  exact isIso_of_mono_of_epi _

private lemma represent {A : C} (n : ℕ) (a : A ⟶ (X.K R n).X n)
    (k : ℕ) (hk : (ComplexShape.down ℕ).next n = k) (ha : a ≫ (X.K R n).d n k = 0) :
    (X.K R n).liftCycles a k hk ha ≫ (X.K R n).homologyπ n ≫
      (X.skeletalTopHomologyIso R n).hom = a ≫ (X.skeletalTopChainIso R n).hom := by
  let e := (X.K R n).isoHomologyπ (n + 1) n (by simp) (X.incoming_zero R n)
  change _ ≫ e.hom ≫ e.inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc, Iso.trans_hom, ← Category.assoc]
  exact congrArg (· ≫ (X.skeletalTopChainIso R n).hom) (liftCycles_i ..)

private abbrev simplexInLayer {n : ℕ} (x : X _⦋n⦌) : X.layer (n + 1) _⦋n⦌ :=
  ⟨x, X.mem_skeleton x⟩

private abbrev sumFaces {n : ℕ} (x : X _⦋n + 1⦌) : R ⟶ ((X.layer (n + 1)).chainComplex R).X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
    (X.layer (n + 1)).ιChainComplex (X.simplexInLayer (X.δ i x))

private lemma sumFaces_incl {n : ℕ} (x : X _⦋n + 1⦌) :
    X.sumFaces R x ≫ (SSet.chainComplexMap (X.skeletalPair (n + 1)).hom R).f n =
      (X.layer (n + 2)).ιChainComplex (X.simplexInLayer x) ≫
        ((X.layer (n + 2)).chainComplex R).d (n + 1) n := by
  erw [ιChainComplex_d, sumFaces, sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  erw [zsmul_comp, ι_chainComplexMap_f]
  rfl

/-- **The cellular differential between simplicial skeleta is the normalized boundary.**
For a simplicial set $X$ with coefficients in an object $R$ of an abelian category admitting
the required coproducts, take the connecting map from the relative homology of the
$(n + 1)$-skeleton modulo the $n$-skeleton, followed by projection relative to the
$(n-1)$-skeleton. Under the identifications with normalized chains, this is the alternating
face differential from degree $n+1$ to degree $n$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 139, for the integral cellular differential as the connecting map
followed by relativization for CW skeleta. The identification with the normalized differential
of a simplicial set and the general coefficient objects are derived here. -/
theorem skeletalTopHomologyIso_boundary (n : ℕ) :
    (X.skeletalTopHomologyIso R (n + 1)).inv ≫ (X.skeletalPair (n + 1)).homologyδ R (n + 1) n ≫
      (X.skeletalPair n).homologyπ R n ≫ (X.skeletalTopHomologyIso R n).hom =
        (X.normalizedChainComplex R).d (n + 1) n := by
  apply X.normalizedChainComplex_hom_ext
  intro x _
  let y : R ⟶ ((X.layer (n + 2)).chainComplex R).X (n + 1) :=
    (X.layer (n + 2)).ιChainComplex (X.simplexInLayer x)
  let c := y ≫ (X.π R (n + 1)).f (n + 1)
  have hc : c ≫ (X.K R (n + 1)).d (n + 1) n = 0 := by
    rw [(X.term_zero R (Nat.lt_succ_self n)).eq_zero_of_tgt ((X.K R (n + 1)).d (n + 1) n),
      comp_zero]
  let b := X.sumFaces R x
  let L := (X.layer (n + 1)).chainComplex R
  have hb : b ≫ L.d n ((ComplexShape.down ℕ).next n) = 0 := by
    let j := SSet.chainComplexMap (X.skeletalPair (n + 1)).hom R
    apply (cancel_mono (j.f _)).mp
    erw [zero_comp, Category.assoc, ← j.comm, ← Category.assoc, sumFaces_incl, Category.assoc,
      d_comp_d, comp_zero]
  have e : X.ιNormalizedChainComplex x ≫ (X.skeletalTopHomologyIso R (n + 1)).inv =
      (X.K R (n + 1)).liftCycles c n (by simp) hc ≫ (X.K R (n + 1)).homologyπ (n + 1) := by
    apply (cancel_mono (X.skeletalTopHomologyIso R (n + 1)).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, represent]
    exact (X.skeletalTopChainIso_ι R (n + 1) (X.simplexInLayer x)).symm.trans
      (Category.assoc ..).symm
  have δ := ((X.skeletalPair (n + 1)).shortExact_chainComplexShortComplex R).δ_eq
    (n + 1) n rfl c hc y rfl b (X.sumFaces_incl R x) _ rfl
  have step : X.ιNormalizedChainComplex x ≫ (X.skeletalTopHomologyIso R (n + 1)).inv ≫
      (X.skeletalPair (n + 1)).homologyδ R (n + 1) n = L.liftCycles b _ rfl hb ≫ L.homologyπ n := by
    rw [← Category.assoc, e, Category.assoc]; exact δ
  erw [← Category.assoc, ← Category.assoc,
    Category.assoc _ (X.skeletalTopHomologyIso R (n + 1)).inv, step, Category.assoc]
  change _ ≫ L.homologyπ n ≫ HomologicalComplex.homologyMap (X.π R n) n ≫ _ = _
  rw [homologyπ_naturality_assoc, ← Category.assoc, liftCycles_comp_cyclesMap, represent,
    Category.assoc, top_compare, ιNormalizedChainComplex_d]
  dsimp only [b, sumFaces]
  rw [sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_comp]
  change _ • (_ ≫ (SSet.chainComplexMap _ R).f n ≫ (X.toNormalizedChainComplex R).f n) = _
  erw [← Category.assoc, ι_chainComplexMap_f, ιChainComplex_toNormalizedChainComplex_f]
  rfl

abbrev skeletalDifferential (n : ℕ) :=
  (X.skeletalPair (n + 1)).homologyδ R (n + 1) n ≫ (X.skeletalPair n).homologyπ R n

/-- **Cellular chains of a simplicial set from its skeletal pairs.** In degree $n\ge0$
this complex uses relative simplicial homology of the $n$-skeleton modulo the $(n-1)$-skeleton
of a simplicial set $X$, with empty lower skeleton for $n=0$. Its differential is the connecting
map followed by projection to relative homology. The coefficient object lies in an abelian category
with the coproducts for simplicial chains.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 139, for the integral cellular chain complex of a CW complex. The
construction for simplicial sets with coefficient objects is derived here. -/
@[expose] def skeletalChainComplex : ChainComplex C ℕ :=
  ChainComplex.of (fun n => (X.skeletalPair n).homology R n) (X.skeletalDifferential R) (fun n => by
    dsimp only [skeletalDifferential]
    erw [Category.assoc, ← Category.assoc ((X.skeletalPair (n + 1)).homologyπ R (n + 1)),
      (X.skeletalPair (n + 1)).comp_homologyδ R (n + 1) n rfl, zero_comp, comp_zero])

theorem skeletalChainComplex_d (n : ℕ) : (X.skeletalChainComplex R).d (n + 1) n =
    (X.skeletalPair (n + 1)).homologyδ R (n + 1) n ≫ (X.skeletalPair n).homologyπ R n :=
  ChainComplex.of_d (fun k => (X.skeletalPair k).homology R k) (X.skeletalDifferential R) n

/-- **Simplicial cellular chains are isomorphic to normalized chains.** For a simplicial
set $X$ and an object $R$ of an abelian category admitting the required coproducts, the
complex of relative homology objects of successive skeleta with cellular differentials is
chain-isomorphic to the normalized simplicial chain complex of $X$ with coefficients in $R$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Theorem 2.35, pp. 139–140, for the isomorphism on homology for CW
complexes with integer coefficients. The chain isomorphism for simplicial sets and general
coefficient objects is derived here. -/
def skeletalChainIso : X.skeletalChainComplex R ≅ X.normalizedChainComplex R :=
  HomologicalComplex.Hom.isoOfComponents (fun n => X.skeletalTopHomologyIso R n) (by
    intro i j hij
    obtain rfl : j + 1 = i := hij
    rw [skeletalChainComplex_d]
    exact ((X.skeletalTopHomologyIso R (j + 1)).eq_inv_comp.mp
      (X.skeletalTopHomologyIso_boundary R j).symm).trans (Category.assoc ..).symm)

/-- **Cellular homology of the skeleta computes simplicial homology.** For every simplicial
set $X$, an object $R$ of an abelian category with the required coproducts, and $n\ge0$, the
homology in degree $n$ of the cellular chain complex of the skeleta of $X$ is isomorphic to
ordinary simplicial homology of $X$ with coefficients in $R$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Theorem 2.35, pp. 139–140, for cellular versus singular homology of a
CW complex with integer coefficients. The simplicial-set result is derived here; it does not
compare the singular chains of a geometric realization. -/
def skeletalHomologyIso (n : ℕ) : (X.skeletalChainComplex R).homology n ≅ X.homology R n :=
  (HomologicalComplex.homologyFunctor C _ n).mapIso (X.skeletalChainIso R) ≪≫
    ((X.homotopyEquivNormalizedChainComplex R).toHomologyIso n).symm

end SSet
