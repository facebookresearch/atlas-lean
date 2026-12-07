/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Increasingly filtered chain complexes

For an integer-indexed chain complex, the associated graded at filtration index `p`
uses the quotient by level `p - 1`. We use homological total degree `p + q`.
The zeroth differential is induced by the chain differential; on the first page,
its level-dropping boundary induces a differential of bidegree `(-1,0)`.

## References

* The Stacks Project, Tag 012K, *Spectral sequences: filtered complexes*
  (cohomological indexing, reversed here).
* C. Weibel, *An Introduction to Homological Algebra*, Chapter 5.
-/

public section

universe u v

open CategoryTheory

namespace FilteredChainComplex

variable {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℤ)

/-- An increasing filtration of a chain complex by subcomplexes. -/
structure Filtration where
  /-- The submodule at filtration index `p` in chain degree `n`. -/
  level (p n : ℤ) : Submodule R (C.X n)
  /-- The filtration is increasing. -/
  mono_level {p r : ℤ} (h : p ≤ r) (n : ℤ) : level p n ≤ level r n
  /-- The chain differential preserves every filtration level. -/
  d_mem (p i j : ℤ) {x : C.X i} (hx : x ∈ level p i) :
    (C.d i j).hom x ∈ level p j

namespace Filtration

variable {C} (F : Filtration C)

/-- The preceding filtration level, viewed inside the current level. -/
@[expose] def previous (p n : ℤ) : Submodule R (F.level p n) :=
  (F.level (p - 1) n).comap (F.level p n).subtype

/-- The associated graded module in filtration index `p` and chain degree `n`. -/
abbrev GradedPiece (p n : ℤ) := (F.level p n) ⧸ F.previous p n

/-- The chain differential restricted to one filtration level. -/
@[expose] def levelD (p i j : ℤ) : F.level p i →ₗ[R] F.level p j :=
  ((C.d i j).hom.comp (F.level p i).subtype).codRestrict (F.level p j)
    (fun x => F.d_mem p i j x.property)

/-- Forgetting the level after applying the restricted differential gives the ambient boundary. -/
@[simp] theorem levelD_val (p i j : ℤ) (x : F.level p i) :
    (F.levelD p i j x).val = (C.d i j).hom x.val := rfl

/-- The differential induced on the associated graded by preservation of both levels. -/
def gradedD (p i j : ℤ) : F.GradedPiece p i →ₗ[R] F.GradedPiece p j :=
  (F.previous p i).mapQ (F.previous p j) (F.levelD p i j)
    (fun _ hx => F.d_mem (p - 1) i j hx)

/-- Computing the graded differential only requires differentiating a representative. -/
theorem gradedD_mk (p i j : ℤ) (x : F.level p i) :
    F.gradedD p i j ((F.previous p i).mkQ x) =
      (F.previous p j).mkQ (F.levelD p i j x) :=
  Submodule.mapQ_apply _ _ _ _

/-- Two successive differentials on the associated graded vanish. -/
theorem gradedD_comp_apply (p i j k : ℤ) (x : F.GradedPiece p i) :
    F.gradedD p j k (F.gradedD p i j x) = 0 := by
  refine Submodule.Quotient.induction_on (F.previous p i) x ?_
  intro y
  have hy : F.levelD p j k (F.levelD p i j y) = 0 := by
    apply Subtype.ext
    exact congrArg (fun f : C.X i ⟶ C.X k => f.hom (y : C.X i)) (C.d_comp_d i j k)
  change F.gradedD p j k (F.gradedD p i j ((F.previous p i).mkQ y)) = 0
  rw [F.gradedD_mk, F.gradedD_mk, hy, map_zero]

/-- The complex at a single filtration quotient `F_p C / F_{p-1} C`, with the
homological grading of the original complex. -/
@[expose, simps X d] def associatedGraded (p : ℤ) : ChainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (F.GradedPiece p n)
  d i j := ModuleCat.ofHom (F.gradedD p i j)
  shape i j hij := by
    have hd : F.gradedD p i j = 0 := by
      apply LinearMap.ext
      intro z
      refine Submodule.Quotient.induction_on (F.previous p i) z ?_
      intro y
      have hy : F.levelD p i j y = 0 := by
        apply Subtype.ext
        exact congrArg (fun f : C.X i ⟶ C.X j => f.hom (y : C.X i)) (C.shape i j hij)
      change F.gradedD p i j ((F.previous p i).mkQ y) = 0
      rw [F.gradedD_mk, hy, map_zero]
    exact congrArg ModuleCat.ofHom hd
  d_comp_d' i j k _ _ := by
    have hd : (F.gradedD p j k).comp (F.gradedD p i j) = 0 :=
      LinearMap.ext (F.gradedD_comp_apply p i j k)
    exact congrArg ModuleCat.ofHom hd

/-- The zeroth page in bidegree `(p,q)` has total chain degree `p + q`. -/
abbrev E₀ (p q : ℤ) := F.GradedPiece p (p + q)

/-- The zeroth-page differential has bidegree `(0,-1)`. -/
@[expose] def d₀ (p q : ℤ) : F.E₀ p q →ₗ[R] F.E₀ p (q - 1) :=
  F.gradedD p (p + q) (p + (q - 1))

/-- A representative is a cycle on the associated graded precisely when its differential
belongs to the preceding filtration level. -/
theorem gradedD_mk_eq_zero_iff (p i j : ℤ) (x : F.level p i) :
    F.gradedD p i j ((F.previous p i).mkQ x) = 0 ↔
      (C.d i j).hom x.val ∈ F.level (p - 1) j := by
  rw [F.gradedD_mk]
  exact Submodule.Quotient.mk_eq_zero _

/-- Equality with a graded boundary means equality with a differential modulo the
preceding filtration level. -/
theorem gradedD_mk_eq_iff (p i j : ℤ) (y : F.level p i) (x : F.level p j) :
    F.gradedD p i j ((F.previous p i).mkQ y) = (F.previous p j).mkQ x ↔
      x.val - (C.d i j).hom y.val ∈ F.level (p - 1) j := by
  rw [F.gradedD_mk]
  calc
    _ ↔ (F.previous p j).mkQ (x - F.levelD p i j y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact eq_comm
    _ ↔ _ := Submodule.Quotient.mk_eq_zero _

/-- The incoming differential of the associated graded, with codomain its cycles. -/
def toCycles (p n : ℤ) :
    F.GradedPiece p (n + 1) →ₗ[R] (F.gradedD p n (n - 1)).ker :=
  ((F.associatedGraded p).sc' (n + 1) n (n - 1)).moduleCatToCycles

/-- Homology of the associated graded in degree `n`: cycles modulo boundaries. -/
abbrev GradedHomology (p n : ℤ) :=
  (F.gradedD p n (n - 1)).ker ⧸ (F.toCycles p n).range

/-- Mathlib's homology of the `p`-th graded complex in degree `n` is canonically
isomorphic to its explicit module of cycles modulo boundaries. -/
noncomputable def associatedGradedHomologyIso (p n : ℤ) :
    (F.associatedGraded p).homology n ≅ ModuleCat.of R (F.GradedHomology p n) :=
  (F.associatedGraded p).homologyIsoSc' (n + 1) n (n - 1) (by simp) (by simp) ≪≫
    ((F.associatedGraded p).sc' (n + 1) n (n - 1)).moduleCatHomologyIso

/-- The first page in bidegree `(p,q)` is the associated graded homology in degree `p + q`. -/
abbrev E₁ (p q : ℤ) := F.GradedHomology p (p + q)

/-- A filtered element whose differential drops a level gives a graded cycle. -/
def gradedCycle (p n : ℤ) (x : F.level p n)
    (hx : (C.d n (n - 1)).hom x.val ∈ F.level (p - 1) (n - 1)) :
    (F.gradedD p n (n - 1)).ker :=
  ⟨(F.previous p n).mkQ x, (F.gradedD_mk_eq_zero_iff p n (n - 1) x).2 hx⟩

/-- The homology class represented by a filtered element with level-dropping differential. -/
def classOf (p n : ℤ) (x : F.level p n)
    (hx : (C.d n (n - 1)).hom x.val ∈ F.level (p - 1) (n - 1)) :
    F.GradedHomology p n :=
  (F.toCycles p n).range.mkQ (F.gradedCycle p n x hx)

/-- A class vanishes exactly when its representative differs by a lower-level element
from a boundary with a primitive at the current level. -/
theorem classOf_eq_zero_iff (p n : ℤ) (x : F.level p n)
    (hx : (C.d n (n - 1)).hom x.val ∈ F.level (p - 1) (n - 1)) :
    F.classOf p n x hx = 0 ↔
      ∃ y : F.level p (n + 1), x.val - (C.d (n + 1) n).hom y.val ∈ F.level (p - 1) n := by
  constructor
  · intro h
    have hr : F.gradedCycle p n x hx ∈ (F.toCycles p n).range :=
      (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨z, hz⟩ := hr
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (F.previous p (n + 1)) z
    exact ⟨y, (F.gradedD_mk_eq_iff p (n + 1) n y x).1 (congrArg Subtype.val hz)⟩
  · rintro ⟨y, hy⟩
    apply (Submodule.Quotient.mk_eq_zero _).2
    refine ⟨(F.previous p (n + 1)).mkQ y, ?_⟩
    apply Subtype.ext
    exact (F.gradedD_mk_eq_iff p (n + 1) n y x).2 hy

/-- Every associated graded homology class admits a representative at filtration level `p`
whose differential belongs to level `p - 1`. -/
theorem exists_classOf (p n : ℤ) (a : F.GradedHomology p n) :
    ∃ (x : F.level p n) (hx : (C.d n (n - 1)).hom x.val ∈ F.level (p - 1) (n - 1)),
      F.classOf p n x hx = a := by
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (F.toCycles p n).range a
  obtain ⟨x, hrep⟩ := Submodule.Quotient.mk_surjective (F.previous p n) z.val
  have hx : (C.d n (n - 1)).hom x.val ∈ F.level (p - 1) (n - 1) := by
    apply (F.gradedD_mk_eq_zero_iff p n (n - 1) x).1
    change F.gradedD p n (n - 1) (Submodule.Quotient.mk x) = 0
    rw [hrep]
    exact z.property
  have hcy : F.gradedCycle p n x hx = z := Subtype.ext hrep
  exact ⟨x, hx, (congrArg (F.toCycles p n).range.mkQ hcy).trans hz⟩

private theorem ambient_d_d (i j k : ℤ) (x : C.X i) :
    (C.d j k).hom ((C.d i j).hom x) = 0 :=
  congrArg (fun f : C.X i ⟶ C.X k => f.hom x) (C.d_comp_d i j k)

private def representatives (p n : ℤ) : Submodule R (F.level p n) :=
  (F.previous p (n - 1)).comap (F.levelD p n (n - 1))

private def projectRep (p n : ℤ) : F.representatives p n →ₗ[R] F.GradedHomology p n :=
  (F.toCycles p n).range.mkQ.comp
    (((F.previous p n).mkQ.comp (F.representatives p n).subtype).codRestrict _
      (fun x => (F.gradedD_mk_eq_zero_iff p n (n - 1) x.val).2 x.property))

private theorem projectRep_surjective (p n : ℤ) : Function.Surjective (F.projectRep p n) := by
  intro a
  obtain ⟨x, hx, h⟩ := F.exists_classOf p n a
  exact ⟨⟨x, hx⟩, h⟩

private def lowerRep (p n m : ℤ) (hm : m = n - 1) :
    F.representatives p n →ₗ[R] F.level (p - 1) m :=
  (((C.d n m).hom.comp (F.level p n).subtype).comp
    (F.representatives p n).subtype).codRestrict _ (fun x => by subst m; exact x.property)

private def lowerCycle (p n m : ℤ) (hm : m = n - 1) :
    F.representatives p n →ₗ[R] F.representatives (p - 1) m :=
  (F.lowerRep p n m hm).codRestrict _ fun x => by
    change (C.d m (m - 1)).hom ((C.d n m).hom x.val.val) ∈ F.level (p - 1 - 1) (m - 1)
    rw [ambient_d_d]
    exact Submodule.zero_mem _

private def projectLower (p n m : ℤ) (hm : m = n - 1) :
    F.representatives p n →ₗ[R] F.GradedHomology (p - 1) m :=
  (F.projectRep (p - 1) m).comp (F.lowerCycle p n m hm)

private theorem ker_projectRep_le (p n m : ℤ) (hm : m = n - 1) :
    (F.projectRep p n).ker ≤ (F.projectLower p n m hm).ker := by
  subst m
  intro x hx
  have hz : F.classOf p n x.val x.property = 0 := hx
  obtain ⟨y, hy⟩ := (F.classOf_eq_zero_iff p n x.val x.property).1 hz
  change F.classOf (p - 1) (n - 1) (F.lowerCycle p n _ rfl x).val
    (F.lowerCycle p n _ rfl x).property = 0
  apply (F.classOf_eq_zero_iff _ _ _ _).2
  rw [show n - 1 + 1 = n by omega]
  refine ⟨⟨x.val.val - (C.d (n + 1) n).hom y.val, hy⟩, ?_⟩
  change (C.d n (n - 1)).hom x.val.val -
    (C.d n (n - 1)).hom (x.val.val - (C.d (n + 1) n).hom y.val) ∈ F.level (p - 1 - 1) (n - 1)
  rw [map_sub, ambient_d_d, sub_zero, sub_self]
  exact Submodule.zero_mem _

-- Give the differential its target degree explicitly. The index equation is used only
-- in proofs of membership; there is no transport of modules or homology classes.
private noncomputable def firstDTo (p n m : ℤ) (hm : m = n - 1) :
    F.GradedHomology p n →ₗ[R] F.GradedHomology (p - 1) m :=
  ((F.projectRep p n).ker.liftQ (F.projectLower p n m hm) (F.ker_projectRep_le p n m hm)).comp
    (LinearMap.quotKerEquivOfSurjective (F.projectRep p n)
      (F.projectRep_surjective p n)).symm.toLinearMap

private theorem firstDTo_projectRep (p n m : ℤ) (hm : m = n - 1) (x : F.representatives p n) :
    F.firstDTo p n m hm (F.projectRep p n x) = F.projectLower p n m hm x := by
  let e := LinearMap.quotKerEquivOfSurjective (F.projectRep p n) (F.projectRep_surjective p n)
  have he : e.symm (F.projectRep p n x) = (F.projectRep p n).ker.mkQ x := by
    apply e.injective
    exact (e.apply_symm_apply _).trans
      (LinearMap.quotKerEquivOfSurjective_apply_mk (F.projectRep p n)
        (F.projectRep_surjective p n) x).symm
  let g := (F.projectRep p n).ker.liftQ (F.projectLower p n m hm) (F.ker_projectRep_le p n m hm)
  exact (congrArg g he).trans (Submodule.liftQ_apply _ _ _)

private theorem firstDTo_classOf (p n m : ℤ) (hm : m = n - 1) (x : F.level p n)
    (hx : (C.d n (n - 1)).hom x.val ∈ F.level (p - 1) (n - 1)) :
    F.firstDTo p n m hm (F.classOf p n x hx) =
      F.classOf (p - 1) m ⟨(C.d n m).hom x.val, by subst m; exact hx⟩ (by
        exact (ambient_d_d n m (m - 1) x.val).symm ▸ Submodule.zero_mem _) :=
  F.firstDTo_projectRep p n m hm ⟨x, hx⟩

private theorem firstDTo_comp_apply (p n m k : ℤ) (hm : m = n - 1) (hk : k = m - 1)
    (a : F.GradedHomology p n) :
    F.firstDTo (p - 1) m k hk (F.firstDTo p n m hm a) = 0 := by
  obtain ⟨x, rfl⟩ := F.projectRep_surjective p n a
  rw [F.firstDTo_projectRep]
  change F.firstDTo (p - 1) m k hk (F.projectRep _ _ (F.lowerCycle p n m hm x)) = 0
  rw [F.firstDTo_projectRep]
  have h : F.lowerCycle (p - 1) m k hk (F.lowerCycle p n m hm x) = 0 :=
    Subtype.ext (Subtype.ext (ambient_d_d n m k x.val.val))
  exact (congrArg (F.projectRep (p - 1 - 1) k) h).trans (map_zero _)

/-- The first differential on graded homology drops both filtration and total degree by one. -/
noncomputable def firstD (p n : ℤ) :
    F.GradedHomology p n →ₗ[R] F.GradedHomology (p - 1) (n - 1) := F.firstDTo p n _ rfl

/-- On a representative `x`, the first differential is represented by `d x` one
filtration level down. The latter is even an ambient cycle. -/
theorem firstD_classOf (p n : ℤ) (x : F.level p n)
    (hx : (C.d n (n - 1)).hom x.val ∈ F.level (p - 1) (n - 1)) :
    F.firstD p n (F.classOf p n x hx) =
      F.classOf (p - 1) (n - 1) ⟨(C.d n (n - 1)).hom x.val, hx⟩ (by
        exact (ambient_d_d _ _ _ x.val).symm ▸ Submodule.zero_mem _) :=
  F.firstDTo_classOf p n _ rfl x hx

/-- The first differential squares to zero on graded homology. -/
theorem firstD_comp_apply (p n : ℤ) (a : F.GradedHomology p n) :
    F.firstD (p - 1) (n - 1) (F.firstD p n a) = 0 :=
  F.firstDTo_comp_apply p n _ _ rfl rfl a

/-- In homological bidegrees, the first differential has degree `(-1,0)`. -/
noncomputable def d₁ (p q : ℤ) : F.E₁ p q →ₗ[R] F.E₁ (p - 1) q :=
  F.firstDTo p (p + q) (p - 1 + q) (by omega)

/-- In any bidegree `(p,q)`, the first differential of the class of `x` is the
class of its boundary in bidegree `(p-1,q)`. -/
theorem d₁_classOf (p q : ℤ) (x : F.level p (p + q))
    (hx : (C.d (p + q) (p + q - 1)).hom x.val ∈ F.level (p - 1) (p + q - 1)) :
    F.d₁ p q (F.classOf p (p + q) x hx) = F.classOf (p - 1) (p - 1 + q)
      ⟨(C.d (p + q) (p - 1 + q)).hom x.val, by rwa [show p - 1 + q = p + q - 1 by omega]⟩
      (by exact (ambient_d_d _ _ _ x.val).symm ▸ Submodule.zero_mem _) :=
  F.firstDTo_classOf _ _ _ _ x hx

/-- Two successive first-page differentials vanish in every bidegree. -/
theorem d₁_comp_apply (p q : ℤ) (a : F.E₁ p q) : F.d₁ (p - 1) q (F.d₁ p q a) = 0 :=
  F.firstDTo_comp_apply _ _ _ _ _ _ a

end Filtration
end FilteredChainComplex
