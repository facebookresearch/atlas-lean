/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import MathlibExt.Topology.Category.TopCat.Subspace
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ConcreteCategory
import MathlibExt.AlgebraicTopology.SingularSet.Simplex

/-!
# Compact carriers for singular chains and homology classes

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  p. 236 following Theorem 3.26 and p. 244, proof of Proposition 3.33.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Set Opposite
open scoped Simplicial DirectSum

universe u

namespace AlgebraicTopology

variable {R : Type u} [Ring R] (V : ModuleCat.{u} R) (X : TopCat.{u}) (n : ℕ)

private abbrev chains := (singularChainComplexFunctor.{u} (ModuleCat.{u} R)).obj V
private abbrev homology := (singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj V

private lemma map_f_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((chains V).map f).f n ≫ ((chains V).map g).f n = ((chains V).map (f ≫ g)).f n :=
  (HomologicalComplex.congr_hom ((chains V).map_comp f g) n).symm

private lemma hasCarrier_mono {B D : Set X} (h : B ⊆ D) {c : ((chains V).obj X).X n}
    (b : ((chains V).obj (TopCat.of B)).X n)
    (hb : (((chains V).map (TopCat.subspaceIncl B)).f n).hom b = c) :
    ∃ d : ((chains V).obj (TopCat.of D)).X n,
      (((chains V).map (TopCat.subspaceIncl D)).f n).hom d = c := by
  let f := TopCat.subspaceInclOfSubset (X := X) h
  refine ⟨(((chains V).map f).f n).hom b, ?_⟩
  have he := (map_f_comp V n f (TopCat.subspaceIncl D)).trans
    (congrArg (fun g => ((chains V).map g).f n) (TopCat.subspaceInclOfSubset_comp h))
  exact (ConcreteCategory.congr_hom he b).trans hb

/-- **A singular chain is carried by a compact subspace.** For a space $X$, a module $V$
over a ring $R$, and $n\ge 0$, every ordinary singular $n$-chain with coefficients in $V$
is the image of a singular $n$-chain on some compact subset $K\subseteq X$ under inclusion.
No separation hypothesis on $X$ is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Proposition 3.33, p. 244, for compactness of the union of the
simplex images of a representative. -/
theorem exists_compact_carrier_chain
    (c : (((singularChainComplexFunctor.{u} (ModuleCat.{u} R)).obj V).obj X).X n) :
    let C := (singularChainComplexFunctor.{u} (ModuleCat.{u} R)).obj V
    ∃ (K : Set X) (_ : IsCompact K) (b : (C.obj (TopCat.of K)).X n),
      ((C.map (TopCat.subspaceIncl K)).f n).hom b = c := by
  intro C
  classical
  let S := TopCat.toSSet.obj X
  let Z := fun _ : S _⦋n⦌ => V
  let e := ModuleCat.coprodIsoDirectSum Z
  obtain ⟨d, rfl⟩ := ConcreteCategory.bijective_of_isIso e.inv |>.surjective c
  induction d using DirectSum.induction_on with
  | zero => exact ⟨∅, isCompact_empty, 0, by simp; rfl⟩
  | of σ v =>
    let f := X.toSSetObjEquiv _ σ
    let K := Set.range f
    let g : C(_, K) := ⟨fun t => ⟨f t, ⟨t, rfl⟩⟩, f.continuous.subtype_mk _⟩
    let T := TopCat.toSSet.obj (TopCat.of K)
    let τ : T _⦋n⦌ := ((TopCat.of K).toSSetObjEquiv _).symm g
    let i := TopCat.subspaceIncl (X := X) K
    have hσ : (TopCat.toSSet.map i).app _ τ = σ := by
      apply (X.toSSetObjEquiv _).injective
      ext t
      rw [TopCat.toSSetObjEquiv_map_apply, show (TopCat.of K).toSSetObjEquiv _ τ = g from
        Equiv.apply_symm_apply ..]
      rfl
    refine ⟨K, isCompact_range f.continuous, (T.ιChainComplex (R := V) τ).hom v, ?_⟩
    have h₁ := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f T S (TopCat.toSSet.map i) V τ) v
    have h₂ := ConcreteCategory.congr_hom (ModuleCat.lof_coprodIsoDirectSum_inv Z σ) v
    rw [hσ] at h₁
    exact h₁.trans h₂.symm
  | add d d' hd hd' =>
    obtain ⟨K, hK, a, ha⟩ := hd
    obtain ⟨L, hL, b, hb⟩ := hd'
    obtain ⟨a', ha'⟩ := hasCarrier_mono V X n (Set.subset_union_left (t := L)) a ha
    obtain ⟨b', hb'⟩ := hasCarrier_mono V X n (Set.subset_union_right (s := K)) b hb
    exact ⟨K ∪ L, hK.union hL, a' + b', by rw [map_add, ha', hb', map_add]; rfl⟩

/-- **A singular homology class comes from a compact subspace.** For any space $X$, any
module $V$ over a ring $R$, and $n\ge 0$, every class in $H_n(X;V)$ is the image of a
class in $H_n(K;V)$ under inclusion for some compact $K\subseteq X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Proposition 3.33, p. 244, applied to the compact subsets. -/
theorem exists_compact_carrier_homology
    (a : ((singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj V).obj X) :
    let H := (singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj V
    ∃ (K : Set X) (_ : IsCompact K) (b : H.obj (TopCat.of K)),
      (H.map (TopCat.subspaceIncl K)).hom b = a := by
  intro H
  let C := (chains V).obj X
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance a
  obtain ⟨K, hK, b, hb⟩ := exists_compact_carrier_chain V X n ((C.iCycles n).hom z)
  let D := (chains V).obj (TopCat.of K)
  let i := (chains V).map (TopCat.subspaceIncl K)
  let j := (ComplexShape.down ℕ).next n
  have hz : (C.d n j).hom ((C.iCycles n).hom z) = 0 :=
    ConcreteCategory.congr_hom (C.iCycles_d n j) z
  have hd : (D.d n j).hom b = 0 := by
    apply (ModuleCat.mono_iff_injective (f := i.f j)).mp inferInstance
    change (i.f j).hom ((D.d n j).hom b) = (i.f j).hom 0
    rw [map_zero]
    exact (ConcreteCategory.congr_hom (i.comm n j) b).symm.trans
      ((congrArg (C.d n j).hom hb).trans hz)
  let w := D.cyclesMk b j rfl hd
  have hw : (D.iCycles n).hom w = b := D.i_cyclesMk b j rfl hd
  have he : (cyclesMap i n).hom w = z := by
    apply (ModuleCat.mono_iff_injective (f := C.iCycles n)).mp inferInstance
    exact (ConcreteCategory.congr_hom (cyclesMap_i i n) w).trans
      ((congrArg (i.f n).hom hw).trans hb)
  refine ⟨K, hK, (D.homologyπ n).hom w, ?_⟩
  exact (ConcreteCategory.congr_hom (homologyπ_naturality i n) w).trans
    (congrArg (C.homologyπ n).hom he)

set_option backward.isDefEq.respectTransparency false in
/-- **Local images of a homology class vanish off a compact set.** For a space $X$, a module
$V$ over a ring $R$, and $a\in H_n(X;V)$ with $n\ge 0$, there is a compact subset $K$ such
that for every $x\notin K$, the image of $a$ in $H_n(X,X\setminus\{x\};V)$ is zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 236, after Theorem 3.26, for the compact-support observation in the
fundamental-class argument on a manifold. The result for arbitrary classes, spaces, degrees and
module coefficients over any ring is proved here. -/
theorem exists_compact_localImage_eq_zero
    (a : ((singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj V).obj X) :
    ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K,
      (singularHomologyPairQuotientMap (ModuleCat R) V (TopPair.ofSubset ({x}ᶜ : Set X)) n).hom a =
        0 := by
  obtain ⟨K, hK, b, rfl⟩ := exists_compact_carrier_homology V X n a
  refine ⟨K, hK, ?_⟩
  intro x hx
  let P := TopPair.ofSubset ({x}ᶜ : Set X)
  have hsub : K ⊆ ({x}ᶜ : Set X) := fun y hy he => hx ((Set.mem_singleton_iff.mp he) ▸ hy)
  let f := TopCat.subspaceInclOfSubset (X := X) hsub
  have hfac : (homology V n).map (TopCat.subspaceIncl K) =
      (homology V n).map f ≫ (homology V n).map P.map := by
    rw [← (homology V n).map_comp]
    rfl
  have hzero := singularHomologyMap_snd_comp_singularHomologyPairQuotientMap (ModuleCat R) V P n
  have h : (homology V n).map (TopCat.subspaceIncl K) ≫
      singularHomologyPairQuotientMap (ModuleCat R) V P n = 0 := by
    rw [hfac, Category.assoc, hzero, comp_zero]
  exact ConcreteCategory.congr_hom h b

/-- **Everywhere nonzero local images force compactness.** If a class in ordinary singular
homology $H_n(X;V)$ has nonzero image in $H_n(X,X\setminus\{x\};V)$ for every $x\in X$,
then $X$ is compact. Here $V$ is a module over a ring and $n\ge 0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 236, after Theorem 3.26, for the fundamental-class compactness
argument. The criterion for arbitrary spaces, degrees and module coefficients over any ring is
proved here. -/
theorem compactSpace_of_nonzero_localImage
    (a : ((singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj V).obj X)
    (ha : ∀ x : X,
      (singularHomologyPairQuotientMap (ModuleCat R) V (TopPair.ofSubset ({x}ᶜ : Set X)) n).hom a ≠
        0) :
    CompactSpace X := by
  obtain ⟨K, hK, h⟩ := exists_compact_localImage_eq_zero V X n a
  have heq : K = Set.univ := Set.eq_univ_of_forall fun x => by
    by_contra hx
    exact ha x (h x hx)
  exact isCompact_univ_iff.mp (heq ▸ hK)

end AlgebraicTopology
