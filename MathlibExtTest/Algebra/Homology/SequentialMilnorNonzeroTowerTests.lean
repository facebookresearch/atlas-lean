/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorSplit
public import MathlibExt.Algebra.Homology.SequentialMilnorArtinian
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
meta import Mathlib.Tactic.Ring

/-!
# Nonzero Milnor coordinates for a nonidentity inverse tower

Each transition is multiplication by two over ZMod 3. Its actual inverse is again
multiplication by two, giving degreewise sections and epimorphy of the complex difference.
The compatible family 1,2,1,2,… is defined before the Milnor edge, then mapped to the limit
complex through its cone. Its degree-zero homology class has Milnor coordinates one and
two. Native finite-dimensional module data also earns the Artinian comparison hypothesis.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace SequentialMilnorNonzeroTowerTests

private abbrev R := ZMod 3
private instance instPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev C := ModuleCat.{0} R
private abbrev M : C := ModuleCat.of R R
private abbrev S := ChainComplex.single₀ C

private def scalar (r : R) : M ⟶ M := ModuleCat.ofHom (r • LinearMap.id)
private lemma scalar_one : scalar 1 = 𝟙 M := by
  apply ModuleCat.hom_ext
  ext x
  simp [scalar]
private lemma scalar_comp (r s : R) : scalar r ≫ scalar s = scalar (s * r) := by
  apply ModuleCat.hom_ext
  ext x
  change s * (r * x) = (s * r) * x
  exact (mul_assoc s r x).symm
private lemma two_square : (2 : R) * 2 = 1 := by decide

private def V : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun _ => M) (fun _ => scalar 2)
private def K : ℕᵒᵖ ⥤ ChainComplex C ℕ := V ⋙ S

private lemma V_succ (n : ℕ) : V.map (homOfLE (Nat.le_succ n)).op = scalar 2 :=
  Functor.ofOpSequence_map_homOfLE_succ (fun _ => scalar 2) n
private lemma K_succ (n : ℕ) : K.map (homOfLE (Nat.le_succ n)).op = S.map (scalar 2) := by
  change S.map (V.map (homOfLE (Nat.le_succ n)).op) = _
  rw [V_succ]

private lemma seed_step (n : ℕ) : scalar ((2 : R) ^ (n + 1)) ≫ scalar 2 =
    scalar ((2 : R) ^ n) := by
  rw [scalar_comp]
  congr 1
  calc
    (2 : R) * 2 ^ (n + 1) = 2 ^ n * (2 * 2) := by rw [pow_succ]; ring
    _ = 2 ^ n := by rw [two_square, mul_one]

private def seed : (Functor.const ℕᵒᵖ).obj M ⟶ V :=
  NatTrans.ofOpSequence (fun n => scalar ((2 : R) ^ n)) (fun n => by
    change 𝟙 M ≫ scalar ((2 : R) ^ n) =
      scalar ((2 : R) ^ (n + 1)) ≫ V.map (homOfLE (Nat.le_succ n)).op
    rw [V_succ, Category.id_comp, seed_step])

private def cone : Cone V := ⟨M, seed⟩
private def complexCone : Cone K := S.mapCone cone
private def toLimit : S.obj M ⟶ limit K := limit.lift K complexCone

private lemma toLimit_π (n : ℕ) : toLimit ≫ limit.π K (op n) =
    S.map (scalar ((2 : R) ^ n)) :=
  limit.lift_π K complexCone (op n)

private def sections : SequentialDegreeSections K :=
  fun i _ => (S.map (scalar 2)).f i

private lemma sections_split (i n : ℕ) :
    sections i n ≫ (K.map (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _ := by
  have hc : S.map (scalar 2) ≫ S.map (scalar 2) = 𝟙 (S.obj M) := by
    rw [← S.map_comp, scalar_comp, two_square, scalar_one, S.map_id]
  have hi := congrArg (fun f : S.obj M ⟶ S.obj M => f.f i) hc
  change (S.map (scalar 2)).f i ≫ (K.map (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _
  rw [K_succ]
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using hi

private theorem difference_epi : Epi (sequentialDifference K) :=
  epi_sequentialDifference_of_degree_sections K sections sections_split
private abbrev rel : (ComplexShape.down ℕ).Rel 1 0 := by simp
private def E := sequentialMilnorShortComplex K difference_epi 1 0 rel
private def edge := sequentialMilnorEdge K difference_epi 1 0 rel

-- The source class is the actual degree-zero cycle projection, not an edge preimage.
private def rawClass : M ⟶ (S.obj M).homology 0 :=
  (singleObjCyclesSelfIso (ComplexShape.down ℕ) 0 M).inv ≫ (S.obj M).homologyπ 0
private def coordinate : (S.obj M).homology 0 ⟶ M :=
  (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 M).hom
private lemma rawClass_coordinate : rawClass ≫ coordinate = 𝟙 M := by
  unfold rawClass coordinate
  rw [Category.assoc, homologyπ_singleObjHomologySelfIso_hom, Iso.inv_hom_id]

private def point : (limit K).homology 0 :=
  (rawClass ≫ homologyMap toLimit 0).hom (1 : R)
private def read (n : ℕ) : limit (sequentialHomologyTower K 0) →ₗ[R] R :=
  (limit.π (sequentialHomologyTower K 0) (op n) ≫ coordinate).hom

private lemma class_edge_coordinate (n : ℕ) :
    rawClass ≫ homologyMap toLimit 0 ≫ edge ≫
      limit.π (sequentialHomologyTower K 0) (op n) ≫ coordinate = scalar ((2 : R) ^ n) := by
  have hhom : homologyMap toLimit 0 ≫ homologyMap (limit.π K (op n)) 0 =
      homologyMap (S.map (scalar ((2 : R) ^ n))) 0 :=
    (homologyMap_comp toLimit (limit.π K (op n)) 0).symm.trans
      (congrArg (fun f => homologyMap f 0) (toLimit_π n))
  have hn : homologyMap (S.map (scalar ((2 : R) ^ n))) 0 ≫ coordinate =
      coordinate ≫ scalar ((2 : R) ^ n) :=
    singleObjHomologySelfIso_hom_naturality (ComplexShape.down ℕ) 0 (scalar ((2 : R) ^ n))
  calc
    _ = rawClass ≫ homologyMap toLimit 0 ≫ homologyMap (limit.π K (op n)) 0 ≫
        coordinate := by rw [sequentialMilnorEdge_π_assoc]
    _ = rawClass ≫ (homologyMap toLimit 0 ≫ homologyMap (limit.π K (op n)) 0) ≫
        coordinate := by rw [Category.assoc]
    _ = rawClass ≫ homologyMap (S.map (scalar ((2 : R) ^ n))) 0 ≫ coordinate := by rw [hhom]
    _ = rawClass ≫ coordinate ≫ scalar ((2 : R) ^ n) := by rw [hn]
    _ = scalar ((2 : R) ^ n) := by rw [← Category.assoc, rawClass_coordinate, Category.id_comp]

private lemma point_coordinate (n : ℕ) : read n (edge.hom point) = (2 : R) ^ n := by
  have h := ConcreteCategory.congr_hom (class_edge_coordinate n) (1 : R)
  simpa [point, read, scalar, smul_eq_mul] using h

private theorem artinian_terms (i n : ℕ) : IsArtinian R ((K.obj (op n)).X i) := by
  cases i with
  | zero => change IsArtinian R R; infer_instance
  | succ i => change IsArtinian R (0 : C); infer_instance

private def tau : K ⟶ K := NatTrans.ofOpSequence (fun _ => S.map (scalar 2)) (fun n => by
  simp only [K_succ])

private lemma mapped_edge_coordinate : homologyMap (limMap tau) 0 ≫ edge ≫
    limit.π (sequentialHomologyTower K 0) (op 0) ≫ coordinate =
      edge ≫ limit.π (sequentialHomologyTower K 0) (op 0) ≫ coordinate ≫ scalar 2 := by
  rw [sequentialMilnorEdge_naturality_assoc, limMap_π_assoc]
  change edge ≫ limit.π (sequentialHomologyTower K 0) (op 0) ≫
    homologyMap (S.map (scalar 2)) 0 ≫ coordinate = _
  rw [singleObjHomologySelfIso_hom_naturality]

private lemma mapped_point_value :
    read 0 (edge.hom ((homologyMap (limMap tau) 0).hom point)) = 2 := by
  have h := ConcreteCategory.congr_hom mapped_edge_coordinate point
  change read 0 (edge.hom ((homologyMap (limMap tau) 0).hom point)) =
    (scalar 2).hom (read 0 (edge.hom point)) at h
  rw [point_coordinate 0] at h
  exact h.trans (by change (2 : R) * 1 = 2; exact mul_one _)

example : scalar 2 ≠ 𝟙 M := by
  intro h
  have hx := ConcreteCategory.congr_hom h (1 : R)
  have hv : (2 : R) = 1 := by simpa [scalar, smul_eq_mul] using hx
  exact (by decide : (2 : R) ≠ 1) hv

example : Epi (sequentialDifference K) := difference_epi

example : E.ShortExact := sequentialMilnorShortComplex_shortExact K difference_epi 1 0 rel

example : read 0 (edge.hom point) = 1 := by simpa using point_coordinate 0

example : read 1 (edge.hom point) = 2 := by simpa using point_coordinate 1

example : point ≠ 0 := by
  intro h
  have hv := point_coordinate 0
  rw [h, edge.hom.map_zero, (read 0).map_zero] at hv
  exact one_ne_zero hv.symm

example : IsIso (sequentialMilnorEdge K
    (epi_sequentialDifference_of_degreewise_isArtinian K artinian_terms) 1 0 rel) :=
  isIso_sequentialMilnorEdge_of_degreewise_isArtinian K artinian_terms 1 0 rel

example : (sequentialMilnorShortComplexMap difference_epi difference_epi tau 1 0 rel).τ₂ =
    homologyMap (limMap tau) 0 :=
  sequentialMilnorShortComplexMap_τ₂ difference_epi difference_epi tau 1 0 rel

example : homologyMap (limMap tau) 0 ≫ edge =
    edge ≫ limMap (sequentialHomologyTowerMap tau 0) :=
  sequentialMilnorEdge_naturality difference_epi difference_epi tau 1 0 rel

example : read 0 (edge.hom
    ((sequentialMilnorShortComplexMap difference_epi difference_epi tau 1 0 rel).τ₂.hom
      point)) = 2 := by
  rw [sequentialMilnorShortComplexMap_τ₂]
  exact mapped_point_value

end SequentialMilnorNonzeroTowerTests
