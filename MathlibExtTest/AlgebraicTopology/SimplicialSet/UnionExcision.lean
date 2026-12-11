/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.UnionExcision
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.Algebra.Category.Grp.Abelian

open CategoryTheory Limits HomologicalComplex SSet Opposite
open scoped Simplicial

noncomputable section

namespace UnionExcisionTest

private abbrev R := AddCommGrpCat.of ℤ
private abbrev face (s : Finset (Fin 3)) := stdSimplex.face.{0} s
private abbrev A := face {0, 2}
private abbrev B := face {0, 1} ⊔ face {1, 2}
private abbrev I := (A ⊓ B).toSSet
private abbrev U := (A ⊔ B).toSSet
private abbrev iB := Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)
private abbrev jA := Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)
private abbrev jB := Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)
private abbrev gen {X : SSet.{0}} {k : ℕ} (x : X _⦋k⦌) := X.ιChainComplex (R := R) x

private def e02 : A.toSSet _⦋1⦌ := ⟨stdSimplex.edge 2 0 2 (by decide),
  (stdSimplex.mem_face_iff _ _).mpr (fun i => by fin_cases i <;> decide)⟩
private def e01 : B.toSSet _⦋1⦌ := ⟨stdSimplex.edge 2 0 1 (by decide),
  Or.inl ((stdSimplex.mem_face_iff _ _).mpr (fun i => by fin_cases i <;> decide))⟩
private def e12 : B.toSSet _⦋1⦌ := ⟨stdSimplex.edge 2 1 2 (by decide),
  Or.inr ((stdSimplex.mem_face_iff _ _).mpr (fun i => by fin_cases i <;> decide))⟩
private def v0 : I _⦋0⦌ := ⟨stdSimplex.const 2 0 _,
  (stdSimplex.mem_face_iff _ _).mpr (fun i => by fin_cases i; decide),
  Or.inl ((stdSimplex.mem_face_iff _ _).mpr (fun i => by fin_cases i; decide))⟩
private def v2 : I _⦋0⦌ := ⟨stdSimplex.const 2 2 _,
  (stdSimplex.mem_face_iff _ _).mpr (fun i => by fin_cases i; decide),
  Or.inr ((stdSimplex.mem_face_iff _ _).mpr (fun i => by fin_cases i; decide))⟩

private abbrev a := -gen e02
private abbrev b := gen e01 + gen e12
private abbrev z := a ≫ (SSet.chainComplexMap jA R).f 1 + b ≫ (SSet.chainComplexMap jB R).f 1
private abbrev w := gen v2 - gen v0

private lemma edge_d {X : SSet.{0}} (e : X _⦋1⦌) : gen e ≫ (X.chainComplex R).d 1 0 =
    gen (X.δ 0 e) - gen (X.δ 1 e) := by
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
  simp [gen, sub_eq_add_neg]

private lemma hb : w ≫ (SSet.chainComplexMap iB R).f 0 = b ≫ (B.toSSet.chainComplex R).d 1 0 := by
  have h0 : iB.app _ v0 = B.toSSet.δ 1 e01 := by apply Subtype.ext; ext i : 1; fin_cases i; rfl
  have h1 : B.toSSet.δ 0 e01 = B.toSSet.δ 1 e12 := by apply Subtype.ext; ext i : 1; fin_cases i; rfl
  have h2 : iB.app _ v2 = B.toSSet.δ 0 e12 := by apply Subtype.ext; ext i : 1; fin_cases i; rfl
  simp only [w, b, Preadditive.sub_comp, Preadditive.add_comp, SSet.ι_chainComplexMap_f, edge_d]
  rw [h0, h1, h2]; abel

private lemma hz : z ≫ (U.chainComplex R).d 1 0 = 0 := by
  have h0 : U.δ 1 (jA.app _ e02) = U.δ 1 (jB.app _ e01) := by
    apply Subtype.ext; ext i : 1; fin_cases i; rfl
  have h1 : U.δ 0 (jB.app _ e01) = U.δ 1 (jB.app _ e12) := by
    apply Subtype.ext; ext i : 1; fin_cases i; rfl
  have h2 : U.δ 0 (jA.app _ e02) = U.δ 0 (jB.app _ e12) := by
    apply Subtype.ext; ext i : 1; fin_cases i; rfl
  simp only [z, a, b, Preadditive.add_comp, Preadditive.neg_comp, SSet.ι_chainComplexMap_f, edge_d]
  rw [h0, h1, h2]; abel

private abbrev loopClass := (U.chainComplex R).liftCycles z 0 (by simp) hz ≫
  (U.chainComplex R).homologyπ 1
private abbrev diffClass := (I.chainComplex R).liftCycles w 0 (by simp) (by simp) ≫
  (I.chainComplex R).homologyπ 0

-- The union is the three-edge circuit. With the chord first, the answer is v0 - v2.
private lemma loop_delta : loopClass ≫ Subcomplex.unionBoundary A B R 0 = -diffClass := by
  obtain ⟨w', ⟨hw', hb', hh⟩, _⟩ := Subcomplex.unionBoundary_split A B R 0 a b hz
  have : Mono ((SSet.chainComplexMap iB R).f 0) :=
    inferInstanceAs (Mono ((SSet.chainComplexMap (SSetPair.of iB).hom R).f 0))
  have e : w' = w := (cancel_mono ((SSet.chainComplexMap iB R).f 0)).mp (hb'.trans hb.symm)
  subst w'; exact (Category.assoc _ _ _).trans hh

-- The endpoints lie in different components of the intersection. Read the coefficient at 0.
private def readVertex : (I.chainComplex R).X 0 ⟶ R :=
  Sigma.desc (fun x : I _⦋0⦌ => if x.val 0 = 0 then 𝟙 R else 0)

private lemma read_gen (x : I _⦋0⦌) : gen x ≫ readVertex = if x.val 0 = 0 then 𝟙 R else 0 :=
  Sigma.ι_comp_desc ..

private lemma read_d : (I.chainComplex R).d 1 0 ≫ readVertex = 0 := by
  apply SSet.chainComplex_hom_ext
  intro e
  rw [← Category.assoc, edge_d, Preadditive.sub_comp, read_gen, read_gen, comp_zero]
  have hA := (stdSimplex.mem_face_iff _ _).mp e.property.1
  have ht : ∀ x y : Fin 3, x ∈ ({0, 2} : Finset _) → y ∈ ({0, 2} : Finset _) →
      (x ∈ ({0, 1} : Finset _) ∧ y ∈ ({0, 1} : Finset _) ∨
       x ∈ ({1, 2} : Finset _) ∧ y ∈ ({1, 2} : Finset _)) → x = y := by decide
  have eq : e.val 1 = e.val 0 := by
    apply ht _ _ (hA 1) (hA 0)
    rcases e.property.2 with h | h
    · have h' := (stdSimplex.mem_face_iff _ _).mp h; exact Or.inl ⟨h' 1, h' 0⟩
    · have h' := (stdSimplex.mem_face_iff _ _).mp h; exact Or.inr ⟨h' 1, h' 0⟩
  change (if e.val 1 = 0 then 𝟙 R else 0) - (if e.val 0 = 0 then 𝟙 R else 0) = 0
  rw [eq, sub_self]

private abbrev reader := (I.chainComplex R).homologyι 0 ≫
  (I.chainComplex R).descOpcycles readVertex 1 (by simp) read_d

private lemma diff_read : diffClass ≫ reader = -𝟙 R := by
  dsimp only [diffClass, reader]
  rw [Category.assoc, homology_π_ι_assoc, ← Category.assoc, liftCycles_i, p_descOpcycles]
  rw [Preadditive.sub_comp, read_gen, read_gen]
  change (if (2 : Fin 3) = 0 then 𝟙 R else 0) - (if (0 : Fin 3) = 0 then 𝟙 R else 0) = _
  simp

-- Over the integers the wrong sign gives -1, not +1, when evaluated at vertex 0.
example : (loopClass ≫ Subcomplex.unionBoundary A B R 0 ≫ reader) (1 : ℤ) = 1 := by
  rw [← Category.assoc, loop_delta, Preadditive.neg_comp, diff_read, neg_neg]
  rfl

-- The inverse-excision route on the same actual circuit gives the opposite integer.
example : ((loopClass ≫ ((SSetPair.of jA).homologyπ R 1 ≫
    (Subcomplex.unionExcisionIso A B R 1).inv ≫ (SSetPair.of iB).homologyδ R 1 0)) ≫ reader)
      (1 : ℤ) = -1 := by
  erw [Subcomplex.unionExcision_boundary, Preadditive.comp_neg, loop_delta, neg_neg, diff_read]
  rfl

-- Excision does not need a nonempty intersection, including in degree zero.
example : face {0} ⊓ face {2} = ⊥ ∧
    IsIso (SSetPair.homologyMap (Subcomplex.excisionInclusion (face {0}) (face {2})) R 0) := by
  refine ⟨?_, Subcomplex.isIso_excisionInclusion_homologyMap _ _ _ _⟩
  rw [stdSimplex.face_inter_face, show ({0} ⊓ {2} : Finset (Fin 3)) = ∅ by decide,
    stdSimplex.face_empty]

-- Glue both ends of the simplicial interval to one point. This attaching map is not mono,
-- but the map from the interval relative to its boundary to the loop relative to the point
-- is already invertible on chains, not just on homology.
private abbrev ends := (boundary.{0} 1).ι
private abbrev collapse : (boundary.{0} 1).toSSet ⟶ Δ[0] := SSet.const (stdSimplex.const 0 0 _)
private abbrev seam := pushout.inr ends collapse
private instance : Mono seam :=
  Adhesive.mono_of_isPushout_of_mono_left (IsPushout.of_hasPushout _ _)
private abbrev glue : SSetPair.of ends ⟶ SSetPair.of seam :=
  SSetPair.homMk collapse (pushout.inl ends collapse) pushout.condition.symm

example : ¬ Mono collapse ∧ IsIso (SSetPair.chainComplexMap glue R) := by
  refine ⟨?_, SSetPair.isIso_chainComplexMap_of_isPushout glue R (IsPushout.of_hasPushout ..)⟩
  intro hm
  let v (i : Fin 2) : (boundary.{0} 1).toSSet _⦋0⦌ := ⟨stdSimplex.const 1 i _, by
    rw [boundary_obj_eq_univ 0 1]; trivial⟩
  have h := (NatTrans.mono_iff_mono_app collapse).mp hm (op ⦋0⦌)
  have bad : v 0 = v 1 := (CategoryTheory.mono_iff_injective _).mp h (show
    collapse.app _ (v 0) = collapse.app _ (v 1) from rfl)
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun x => x.val 0) bad)

-- At the H₀ endpoint, both copies of one vertex map to the same class. The sum is epic,
-- not monic: projecting its two equal images back to the first summand would kill 1 in ℤ.
example : let P := face {0}
    let f := SSet.homologyMap (Subcomplex.homOfLE (le_sup_left : P ≤ P ⊔ P)) R 0
    Epi (biprod.desc f f) ∧ ¬ Mono (biprod.desc f f) := by
  intro P f
  refine ⟨(Subcomplex.unionMayerVietoris_exact P P R 0).2, ?_⟩
  intro hm
  have h := (cancel_mono (biprod.desc f f)).mp
    ((biprod.inl_desc f f).trans (biprod.inr_desc f f).symm)
  have hid : 𝟙 (P.toSSet.homology R 0) = 0 :=
    (biprod.inl_fst ..).symm.trans ((congrArg (· ≫ biprod.fst) h).trans (biprod.inr_fst ..))
  let v : P.toSSet _⦋0⦌ := ⟨stdSimplex.const 2 0 _,
    (stdSimplex.mem_face_iff _ _).mpr (fun i => by fin_cases i; decide)⟩
  let c := (P.toSSet.chainComplex R).liftCycles (gen v) 0 (by simp) (by simp) ≫
    (P.toSSet.chainComplex R).homologyπ 0
  have hc : c = 0 := by rw [← Category.comp_id c, hid, comp_zero]
  have hc' : c ≫ P.toSSet.homology₀ε R = 𝟙 R :=
    (Category.assoc _ _ _).trans (P.toSSet.liftCycles_ιChainComplex_homologyπ_homology₀ε R v)
  rw [hc, zero_comp] at hc'
  exact (by decide : (0 : ℤ) ≠ 1) (congrArg (fun k : R ⟶ R => k (1 : ℤ)) hc')

end UnionExcisionTest
