/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.TwoThreeDiskCells
public import MathlibExt.AlgebraicTopology.SingularHomology.TwoThreeDiskProjection
import Mathlib.Tactic

/-! # Integral homology of all subcomplexes and their quotients -/

public noncomputable section
open Set Metric Function DiskFamily DiskFamily.Glued
open CategoryTheory CategoryTheory.Limits ZeroObject AlgebraicTopology
namespace TwoThreeDisks
local notation "Z" => AddCommGrpCat.of ℤ
local notation "H" => singularHomologyℤFunctor
namespace Selection

@[expose]
def firstGroup : Selection → AddCommGrpCat
  | neither => Z
  | two => AddCommGrpCat.of (ZMod 2)
  | three => AddCommGrpCat.of (ZMod 3)
  | both => 0

@[expose]
def survivingGroup : Selection → AddCommGrpCat
  | neither => AddCommGrpCat.of (ℤ × ℤ)
  | two => Z
  | three => Z
  | both => 0

private def survivors (t : Selection) :
    AddCommGrpCat.of (t.complement.Slot →₀ ℤ) ≅ t.survivingGroup := by
  let one (s : Selection) (j : s.Slot) (u : ∀ k : s.Slot, k = j) : (s.Slot →₀ ℤ) ≃+ ℤ :=
    by
      letI : Subsingleton s.Slot := ⟨fun x y ↦ (u x).trans (u y).symm⟩
      exact Finsupp.uniqueAddEquiv j
  cases t with
  | neither =>
    refine AddEquiv.toAddCommGrpIso (show (both.Slot →₀ ℤ) ≃+ (ℤ × ℤ) from ?_)
    exact { toFun := fun v ↦ (v ⟨false, rfl⟩, v ⟨true, rfl⟩)
            invFun := fun v ↦ both.vector v.1 v.2
            left_inv := by intro x; ext ⟨b, h⟩; cases b <;> rfl
            right_inv := by rintro ⟨x, y⟩; rfl
            map_add' := by intros; rfl }
  | two => exact (one three ⟨true, rfl⟩ (by
      rintro ⟨i, h⟩; cases i <;> first | rfl | contradiction)).toAddCommGrpIso
  | three => exact (one two ⟨false, rfl⟩ (by
      rintro ⟨i, h⟩; cases i <;> first | rfl | contradiction)).toAddCommGrpIso
  | both =>
    letI : IsEmpty neither.Slot := ⟨by rintro ⟨i, h⟩; cases i <;> contradiction⟩
    exact (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (neither.Slot →₀ ℤ))).isoZero

end Selection
namespace Part

@[expose]
def subAnswer (p : Part) (n : ℕ) : AddCommGrpCat := match p with
  | empty => 0
  | vertex => if n = 0 then Z else 0
  | family t => match n with
    | 0 => Z | 1 => t.firstGroup | 2 => if t = .both then Z else 0 | _ + 3 => 0

@[expose]
def quotientAnswer (p : Part) (n : ℕ) : AddCommGrpCat := match p with
  | empty | vertex => (family .both).subAnswer n
  | family t => match n with
    | 0 => Z | 1 => 0 | 2 => t.survivingGroup | _ + 3 => 0

end Part
namespace Attaching
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "S" => sphere (0 : V) 1
variable (a : Attaching)
local notation "Full" => Glued (a.family Selection.both)

private def families (t : Selection) (n : ℕ) :
    singularHomologyℤ n (TopCat.of (Glued (a.family t))) ≅
    (Part.family t).subAnswer n := by
  match n with
  | 0 => exact a.zeroIso t
  | 1 =>
    refine a.firstIso t ≪≫ ?_; cases t
    · exact Iso.refl _
    · exact Iso.refl _
    · exact Iso.refl _
    · exact (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (ZMod 1))).isoZero
  | 2 =>
    by_cases h : t = .both
    · subst t; exact a.secondIso
    · change _ ≅ if t = .both then _ else _; rw [ite_eq_right h]
      exact (a.second_proper t h).isoZero
  | k + 3 => exact (a.aboveTwo t _ (by omega)).isoZero

def subcomplexHomology (p : Part) (n : ℕ) :
    singularHomologyℤ n (TopCat.of (a.carrier p)) ≅ p.subAnswer n := by
  cases p with
  | empty =>
    letI : IsEmpty (TopCat.of (a.carrier .empty)) := ⟨fun z ↦ z.prop⟩
    exact ((HomologicalComplex.homologyFunctor AddCommGrpCat (.down ℕ) n).map_isZero
      (isZero_singularChainFunctor_of_isEmpty AddCommGrpCat Z
        (TopCat.of (a.carrier .empty)))).isoZero
  | vertex =>
    let X := a.carrier .vertex
    haveI : Nonempty X := ⟨⟨base vertex, rfl⟩⟩
    haveI : Subsingleton X := ⟨fun x y ↦ Subtype.ext (x.prop.trans y.prop.symm)⟩
    by_cases hn : n = 0
    · subst n; exact singularHomologyℤContractibleZeroIso X
    · change _ ≅ if n = 0 then _ else _; rw [ite_eq_right hn]
      exact (isZero_singularHomologyℤ_of_contractible n hn X).isoZero
  | family t =>
    let h := (a.isClosedEmbedding_inclusion t).isEmbedding.toHomeomorph
    exact (H n).mapIso (TopCat.isoOfHomeo (X := TopCat.of (a.carrier (.family t)))
      (Y := TopCat.of (Glued (a.family t))) h.symm) ≪≫ a.families t n

private def pointGroups (t : Selection) (n : ℕ) :
    singularHomologyℤ n (TopCat.of (Glued (pointFamily t.complement))) ≅
      (Part.family t).quotientAnswer n := by
  match n with
  | 0 => exact (baseHomologyIso (pointFamily t.complement) 0 (by decide) (by decide)).symm ≪≫
      singularHomologyℤContractibleZeroIso Unit
  | 1 => exact (quotient_one t.complement).isoZero
  | 2 => exact (pointTop t.complement).toAddCommGrpIso ≪≫ t.survivors
  | k + 3 => exact (baseHomologyIso (pointFamily t.complement) _ (by omega) (by omega)).symm ≪≫
      (isZero_singularHomologyℤ_of_contractible _ (by omega) Unit).isoZero

def quotientHomology (p : Part) (n : ℕ) :
    singularHomologyℤ n (TopCat.of (Quotient (pin (a.carrier p)))) ≅ p.quotientAnswer n := by
  cases p with
  | empty =>
    exact (H n).mapIso (TopCat.isoOfHomeo (X := TopCat.of (Quotient (pin (a.carrier .empty))))
      (Y := TopCat.of Full) (pinTrivial (A := a.carrier .empty) Set.subsingleton_empty)) ≪≫
      a.families .both n
  | vertex =>
    exact (H n).mapIso (TopCat.isoOfHomeo (X := TopCat.of (Quotient (pin (a.carrier .vertex))))
      (Y := TopCat.of Full) (pinTrivial (A := a.carrier .vertex)
        (show ({base vertex} : Set Full).Subsingleton from Set.subsingleton_singleton))) ≪≫
      a.families .both n
  | family t =>
    exact (H n).mapIso (TopCat.isoOfHomeo (X := TopCat.of (Quotient (pin (a.carrier (.family t)))))
      (Y := TopCat.of (Glued (pointFamily t.complement))) (a.quotientHomeo t)) ≪≫ pointGroups t n

/-- **Integral homology of every subcomplex and quotient of the two-disk circle complex.**

Attach two disks to a circle by maps of degrees two and three. Give $X$ the cell structure
with one vertex, one edge and the two disks. For each subcomplex $A$, the following list
gives all nonzero integral singular homology groups of $A$ and $X/A$, respectively. Here
$X/A$ identifies all points of $A$ with one another; for $A=\varnothing$ nothing is
identified, so $X/\varnothing=X$. The empty subcomplex has no homology. Every
nonempty subcomplex and every quotient have $H_0=\mathbb Z$. The positive-degree groups are:

* Empty or vertex: none for $A$; $H_2=\mathbb Z$ for $X/A$.
* Circle: $H_1=\mathbb Z$ for $A$; $H_2=\mathbb Z^2$ for $X/A$.
* Circle with the degree-two disk: $H_1=\mathbb Z/2$ for $A$; $H_2=\mathbb Z$ for $X/A$.
* Circle with the degree-three disk: $H_1=\mathbb Z/3$ for $A$; $H_2=\mathbb Z$ for $X/A$.
* Full complex: $H_2=\mathbb Z$ for $A$; none for $X/A$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 13(a), printed p. 156. -/
lemma subquotient_table (A : Set Full) (hA : a.CellUnion A) : ∃ p : Part, A = a.carrier p ∧
    ∀ n, Nonempty (singularHomologyℤ n (TopCat.of A) ≅ p.subAnswer n) ∧
      Nonempty (singularHomologyℤ n (TopCat.of (Quotient (pin A))) ≅ p.quotientAnswer n) := by
  obtain ⟨p, rfl⟩ := a.classify hA
  exact ⟨p, rfl, fun n ↦ ⟨⟨a.subcomplexHomology p n⟩, ⟨a.quotientHomology p n⟩⟩⟩

end Attaching
end TwoThreeDisks
