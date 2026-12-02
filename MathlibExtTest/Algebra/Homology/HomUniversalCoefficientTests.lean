/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.HomUniversalCoefficient
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Full-product universal coefficients for finite integer complexes

The chain complex has `ℤ²` in degree zero, `ℤ` in degree minus one, and
differential `(a, b) ↦ 2a`. The coefficient cochain complex has `ℤ` in
degrees minus one and zero, with differential `z ↦ 2z`. Every other term
is zero. Finite coordinate modules are free, and the actual differential
images are projective by the submodule theorem over the PID `ℤ`.

The full Hom differential has negative postcomposition from degree minus
two to minus one and positive postcomposition from minus one to zero.
Degree-zero cohomology has the two parity coordinates: the Ext coordinate
from the cokernel `ℤ/2` and the Hom coordinate from the free kernel `ℤ`.

A parallel tripled fixture keeps the same full integer supports and replaces both
nonzero differentials by multiplication by three. Independent raw cochain classes
have modulo-three decoders. The public left arrow is evaluated on a specified
positive Yoneda pushout, and its negative has the distinct residue two. The
public right arrow preserves the second-coordinate free homology generator and
kills the independently formed first-coordinate class.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex
open CategoryTheory.Abelian
open ChainComplex

namespace MathlibExtTest.Algebra.Homology.HomUniversalCoefficient

private abbrev V (n : ℕ) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (Fin n → ℤ)

private abbrev chainRank (p : ℤ) : ℕ := if p = 0 then 2 else if p = -1 then 1 else 0

private abbrev coefficientRank (q : ℤ) : ℕ := if q = -1 ∨ q = 0 then 1 else 0

private abbrev chainTerm (p : ℤ) : ModuleCat.{0} ℤ := V (chainRank p)

private abbrev coefficientTerm (q : ℤ) : ModuleCat.{0} ℤ := V (coefficientRank q)

private abbrev twiceFirst : V 2 ⟶ V 1 :=
  ModuleCat.ofHom
    { toFun x _ := 2 * x 0
      map_add' x y := by
        funext i
        simp only [Pi.add_apply, mul_add]
      map_smul' r x := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_left_comm 2 r (x 0) }

private abbrev secondCoordinate : V 2 ⟶ V 1 :=
  ModuleCat.ofHom
    { toFun x _ := x 1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

private abbrev chainStep (p : ℤ) : chainTerm (p + 1) ⟶ chainTerm p :=
  if h : p = -1 then by subst p; exact twiceFirst else 0

private abbrev coefficientStep (q : ℤ) : coefficientTerm q ⟶ coefficientTerm (q + 1) :=
  if h : q = -1 then by subst q; exact (2 : ℤ) • 𝟙 (V 1) else 0

private lemma chainStep_square (p : ℤ) : chainStep (p + 1) ≫ chainStep p = 0 := by
  by_cases h : p = -1
  · subst p
    change (0 : V 0 ⟶ V 2) ≫ twiceFirst = 0
    exact CategoryTheory.Limits.zero_comp
  · have hs : chainStep p = 0 := dite_eq_right h
    rw [hs]
    exact CategoryTheory.Limits.comp_zero

private lemma coefficientStep_square (q : ℤ) :
    coefficientStep q ≫ coefficientStep (q + 1) = 0 := by
  by_cases h : q = -1
  · subst q
    change ((2 : ℤ) • 𝟙 (V 1)) ≫ (0 : V 1 ⟶ V 0) = 0
    exact CategoryTheory.Limits.comp_zero
  · have hs : coefficientStep q = 0 := dite_eq_right h
    rw [hs]
    exact CategoryTheory.Limits.zero_comp

private abbrev P : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  ChainComplex.of chainTerm chainStep chainStep_square

private abbrev Q : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of coefficientTerm coefficientStep coefficientStep_square

private lemma reindexedP_d (i j : ℤ) :
    ((cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.obj P).d i j =
      P.d (-i) (-j) := rfl

private lemma p_d_zero_neg_one : P.d 0 (-1) = twiceFirst := by
  have hindex : (-1 : ℤ) + 1 = 0 := by omega
  let statement (i : ℤ) : Prop := HEq (P.d i (-1)) twiceFirst
  have hstep : HEq (chainStep (-1)) twiceFirst := by
    simp only [chainStep, dite_eq_left]
    rfl
  have hbase : statement ((-1 : ℤ) + 1) :=
    (heq_of_eq (ChainComplex.of_d chainTerm chainStep (-1))).trans hstep
  have hzero : statement 0 := Eq.mp (congrArg statement hindex) hbase
  exact eq_of_heq hzero

private lemma p_d_neg_one_neg_two : P.d (-1) (-2) = 0 := by
  let statement (i : ℤ) : Prop := P.d i (-2) = 0
  have hbase : statement ((-2 : ℤ) + 1) := by
    simpa only [statement, P, chainStep,
      dite_eq_right (by decide : (-2 : ℤ) ≠ -1)] using
      (ChainComplex.of_d chainTerm chainStep (-2))
  exact Eq.mp (congrArg statement (by omega : (-2 : ℤ) + 1 = -1)) hbase

private lemma q_d_neg_one_zero_heq :
    HEq (Q.d (-1) 0) ((2 : ℤ) • 𝟙 (V 1)) := by
  let statement (j : ℤ) : Prop := HEq (Q.d (-1) j) ((2 : ℤ) • 𝟙 (V 1))
  have hstep : HEq (coefficientStep (-1)) ((2 : ℤ) • 𝟙 (V 1)) := by
    simp only [coefficientStep, dite_eq_left]
    rfl
  have hbase : statement ((-1 : ℤ) + 1) :=
    (heq_of_eq (CochainComplex.of_d coefficientTerm coefficientStep (-1))).trans hstep
  exact Eq.mp (congrArg statement (by omega : (-1 : ℤ) + 1 = 0)) hbase

private lemma q_d_neg_two_neg_one : Q.d (-2) (-1) = 0 := by
  let statement (j : ℤ) : Prop := Q.d (-2) j = 0
  have hbase : statement ((-2 : ℤ) + 1) := by
    simpa only [statement, Q, coefficientStep,
      dite_eq_right (by decide : (-2 : ℤ) ≠ -1)] using
      (CochainComplex.of_d coefficientTerm coefficientStep (-2))
  exact Eq.mp (congrArg statement (by omega : (-2 : ℤ) + 1 = -1)) hbase

private lemma p_X_coordinate (i : ℤ) : P.X i = V (chainRank i) := rfl

private lemma q_X_coordinate (i : ℤ) : Q.X i = V (coefficientRank i) := rfl

private lemma reindexedP_X_coordinate (i : ℤ) :
    ((cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.obj P).X i =
      V (chainRank (-i)) := rfl

private lemma transportHom_eq_of_heq
    {A B A' B' : ModuleCat.{0} ℤ} (hA : A = A') (hB : B = B')
    (f : A ⟶ B) (g : A' ⟶ B') (h : HEq f g) :
    (eqToIso hA).inv ≫ f ≫ (eqToIso hB).hom = g := by
  subst A'
  subst B'
  simpa only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp, Category.comp_id] using eq_of_heq h

private lemma transportHom_function_heq
    {A B A' B' : ModuleCat.{0} ℤ} (hA : A = A') (hB : B = B') (f : A ⟶ B) :
    HEq (⇑(((eqToIso hA).inv ≫ f ≫ (eqToIso hB).hom).hom)) (⇑f.hom) := by
  subst A'
  subst B'
  simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp, Category.comp_id]
  rfl

private lemma zeroHom_heq
    {A B A' B' : ModuleCat.{0} ℤ} (hA : A = A') (hB : B = B') :
    HEq (0 : A ⟶ B) (0 : A' ⟶ B') := by
  subst A'
  subst B'
  rfl

private lemma differential_heq
    {K : CochainComplex (ModuleCat.{0} ℤ) ℤ} {i i' j j' : ℤ}
    (hi : i = i') (hj : j = j') : HEq (K.d i j) (K.d i' j') := by
  subst i'
  subst j'
  rfl

private lemma chainDifferential_heq
    {K : ChainComplex (ModuleCat.{0} ℤ) ℤ} {i i' j j' : ℤ}
    (hi : i = i') (hj : j = j') : HEq (K.d i j) (K.d i' j') := by
  subst i'
  subst j'
  rfl

private lemma comp_XIsoOfEq_heq
    {K : CochainComplex (ModuleCat.{0} ℤ) ℤ} {i j : ℤ}
    {A : ModuleCat.{0} ℤ} (h : i = j) (f : A ⟶ K.X i) :
    HEq (f ≫ (K.XIsoOfEq h).hom) f := by
  subst j
  simpa only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Category.comp_id] using (show HEq f f from HEq.rfl)

private lemma cochainComponent_heq
    {K L : CochainComplex (ModuleCat.{0} ℤ) ℤ} {n i i' j j' : ℤ}
    (z : CochainComplex.HomComplex.Cochain K L n)
    (hi : i = i') (hj : j = j') (h : i + n = j) (h' : i' + n = j') :
    HEq (z.v i j h) (z.v i' j' h') := by
  subst i'
  subst j'
  rfl

private lemma smulId_heq {A B : ModuleCat.{0} ℤ} (h : A = B) (n : ℤ) :
    HEq (n • 𝟙 A) (n • 𝟙 B) := by
  subst B
  rfl

private lemma transportHom_sum_comp
    {A B C D A' B' C' D' : ModuleCat.{0} ℤ}
    (eA : A ≅ A') (eB : B ≅ B') (eC : C ≅ C') (eD : D ≅ D')
    (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ D) (k : D ⟶ C) (u : ℤˣ) :
    eA.inv ≫ (f ≫ g + u • (h ≫ k)) ≫ eC.hom =
      (eA.inv ≫ f ≫ eB.hom) ≫ (eB.inv ≫ g ≫ eC.hom) +
        u • ((eA.inv ≫ h ≫ eD.hom) ≫ (eD.inv ≫ k ≫ eC.hom)) := by
  simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_units_smul,
    Linear.units_smul_comp, Category.assoc, Iso.hom_inv_id_assoc]

private lemma transportHom_triple_comp
    {A B A' B' : ModuleCat.{0} ℤ} (eA : A ≅ A') (eB : B ≅ B')
    (f : A ⟶ A) (g : A ⟶ B) (h : B ⟶ B) :
    eA.inv ≫ (f ≫ g ≫ h) ≫ eB.hom =
      (eA.inv ≫ f ≫ eA.hom) ≫ (eA.inv ≫ g ≫ eB.hom) ≫
        (eB.inv ≫ h ≫ eB.hom) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private lemma p_coordinate {i : ℤ} {n : ℕ} (h : chainRank i = n) : P.X i = V n :=
  (p_X_coordinate i).trans (congrArg V h)

private lemma q_coordinate {i : ℤ} {n : ℕ} (h : coefficientRank i = n) : Q.X i = V n :=
  (q_X_coordinate i).trans (congrArg V h)

private lemma reindexedP_coordinate {i : ℤ} {n : ℕ} (h : chainRank (-i) = n) :
    ((cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.obj P).X i = V n :=
  (reindexedP_X_coordinate i).trans (congrArg V h)

private lemma projectiveTerms (p : ℤ) : Projective (P.X p) :=
  ModuleCat.projective_of_free (Pi.basisFun ℤ (Fin (chainRank p)))

private lemma projectiveImages (p : ℤ) : Projective (Abelian.image (P.d p (p - 1))) := by
  let f := P.d p (p - 1)
  obtain ⟨r, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid
    (Pi.basisFun ℤ (Fin (chainRank (p - 1)))) f.hom.range
  let e : Abelian.image f ≅ ModuleCat.of ℤ f.hom.range :=
    Abelian.imageIsoImage f ≪≫ ModuleCat.imageIsoRange f
  exact Projective.of_iso e.symm (ModuleCat.projective_of_free b)

private lemma projectiveCycles (p : ℤ) : Projective (P.cycles p) := by
  let _ : Projective (P.X p) := projectiveTerms p
  have hnext : (ComplexShape.down ℤ).next p = p - 1 :=
    (ComplexShape.down ℤ).next_eq' (ComplexShape.down_mk p (p - 1) (by omega))
  let _ : Projective (Abelian.image (P.d p ((ComplexShape.down ℤ).next p))) :=
    Eq.mpr (congrArg (fun j : ℤ => Projective (Abelian.image (P.d p j))) hnext)
      (projectiveImages p)
  exact HomologicalComplex.projective_cycles P p

private abbrev UCT := homUniversalCoefficientSequence P Q 0 projectiveTerms projectiveImages

example : P.X 0 = V 2 := rfl

example : P.X (-1) = V 1 := rfl

example : P.X (-2) = V 0 := rfl

example : Q.X (-1) = V 1 := rfl

example : Q.X 0 = V 1 := rfl

example : Q.X 1 = V 0 := rfl

example : P.d 0 (-1) = twiceFirst := p_d_zero_neg_one

example : Q.d (-1) 0 = (2 : ℤ) • 𝟙 (V 1) :=
  CochainComplex.of_d coefficientTerm coefficientStep (-1)

example : twiceFirst (fun _ => 1) 0 = 2 := rfl

example : (fun _ : Fin 1 => (1 : ℤ)) ∉ LinearMap.range twiceFirst.hom := by
  rintro ⟨x, hx⟩
  have h : 2 * x 0 = 1 := congrFun hx 0
  omega

private abbrev degreeMinusTwoFamily (r : ℤ) : P.X (-r) ⟶ Q.X (r + (-2)) :=
  if h : r = 1 then by subst r; exact 𝟙 (V 1) else 0

private abbrev degreeMinusOneFamily (r : ℤ) : P.X (-r) ⟶ Q.X (r + (-1)) :=
  if h : r = 1 then by subst r; exact 𝟙 (V 1)
  else if h : r = 0 then by subst r; exact secondCoordinate else 0

private abbrev degreeMinusTwo := (homCochainPiEquiv P Q (-2)).symm degreeMinusTwoFamily

private abbrev degreeMinusOne := (homCochainPiEquiv P Q (-1)).symm degreeMinusOneFamily

example : (homCochainPiEquiv P Q (-2)) degreeMinusTwo 1 = 𝟙 (V 1) := by
  rw [AddEquiv.apply_symm_apply]
  rfl

example : (homCochainPiEquiv P Q (-1)) degreeMinusOne 0 = secondCoordinate := by
  rw [AddEquiv.apply_symm_apply]
  rfl

example : (degreeMinusTwo.v 1 (-1) (by omega)).hom
    (fun _ : Fin 1 => (4 : ℤ)) (0 : Fin 1) = 4 := by
  rw [homCochainPiEquiv_symm_v]
  rfl

example : (degreeMinusOne.v 0 (-1) (by omega)).hom
    (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 5) (0 : Fin 1) = 5 := by
  rw [homCochainPiEquiv_symm_v]
  rfl

private lemma degreeMinusTwo_one_heq :
    HEq (degreeMinusTwo.v 1 (-1) (by omega)) (𝟙 (V 1)) := by
  have h := homCochainPiEquiv_symm_v P Q (-2) degreeMinusTwoFamily 1 (-1) (by omega)
  have h' := comp_XIsoOfEq_heq (K := Q) (by omega : (1 : ℤ) + (-2) = -1)
    (degreeMinusTwoFamily 1)
  have hf : HEq (degreeMinusTwoFamily 1) (𝟙 (V 1)) := by
    simp only [degreeMinusTwoFamily, dite_eq_left]
    rfl
  exact (heq_of_eq h).trans (h'.trans hf)

private lemma degreeMinusTwo_two_heq :
    HEq (degreeMinusTwo.v 2 0 (by omega)) (0 : V 0 ⟶ V 1) := by
  have h := homCochainPiEquiv_symm_v P Q (-2) degreeMinusTwoFamily 2 0 (by omega)
  have h' := comp_XIsoOfEq_heq (K := Q) (by omega : (2 : ℤ) + (-2) = 0)
    (degreeMinusTwoFamily 2)
  have hf : degreeMinusTwoFamily 2 = 0 := dite_eq_right (by decide : (2 : ℤ) ≠ 1)
  have hz := zeroHom_heq
    (p_coordinate (i := -2) (n := 0) (by norm_num [chainRank]))
    (q_coordinate (i := 0) (n := 1) (by norm_num [coefficientRank]))
  exact (heq_of_eq h).trans (h'.trans ((heq_of_eq hf).trans hz))

private lemma degreeMinusTwo_zero_heq :
    HEq (degreeMinusTwo.v 0 (-2) (by omega)) (0 : V 2 ⟶ V 0) := by
  have h := homCochainPiEquiv_symm_v P Q (-2) degreeMinusTwoFamily 0 (-2) (by omega)
  have h' := comp_XIsoOfEq_heq (K := Q) (by omega : (0 : ℤ) + (-2) = -2)
    (degreeMinusTwoFamily 0)
  have hf : degreeMinusTwoFamily 0 = 0 := dite_eq_right (by decide : (0 : ℤ) ≠ 1)
  have hz := zeroHom_heq
    (p_coordinate (i := 0) (n := 2) (by norm_num [chainRank]))
    (q_coordinate (i := -2) (n := 0) (by norm_num [coefficientRank]))
  exact (heq_of_eq h).trans (h'.trans ((heq_of_eq hf).trans hz))

private lemma degreeMinusOne_one_heq :
    HEq (degreeMinusOne.v 1 0 (by omega)) (𝟙 (V 1)) := by
  have h := homCochainPiEquiv_symm_v P Q (-1) degreeMinusOneFamily 1 0 (by omega)
  have h' := comp_XIsoOfEq_heq (K := Q) (by omega : (1 : ℤ) + (-1) = 0)
    (degreeMinusOneFamily 1)
  have hf : HEq (degreeMinusOneFamily 1) (𝟙 (V 1)) := by
    simp only [degreeMinusOneFamily, dite_eq_left]
    rfl
  exact (heq_of_eq h).trans (h'.trans hf)

private lemma degreeMinusOne_zero_heq :
    HEq (degreeMinusOne.v 0 (-1) (by omega)) secondCoordinate := by
  have h := homCochainPiEquiv_symm_v P Q (-1) degreeMinusOneFamily 0 (-1) (by omega)
  have h' := comp_XIsoOfEq_heq (K := Q) (by omega : (0 : ℤ) + (-1) = -1)
    (degreeMinusOneFamily 0)
  have hf : HEq (degreeMinusOneFamily 0) secondCoordinate := by
    simp only [degreeMinusOneFamily, dite_eq_right (by decide : (0 : ℤ) ≠ 1),
      dite_eq_left]
    rfl
  exact (heq_of_eq h).trans (h'.trans hf)

private lemma reindexed_d_zero_one_heq :
    HEq (((cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.obj P).d 0 1)
      twiceFirst := by
  have h := heq_of_eq (reindexedP_d 0 1)
  have h' := chainDifferential_heq (K := P) (by omega : -(0 : ℤ) = 0)
    (rfl : -(1 : ℤ) = -1)
  exact h.trans (h'.trans (heq_of_eq p_d_zero_neg_one))

private lemma reindexed_d_one_two_heq :
    HEq (((cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.obj P).d 1 2)
      (0 : V 1 ⟶ V 0) := by
  have h := heq_of_eq (reindexedP_d 1 2)
  have hp := heq_of_eq p_d_neg_one_neg_two
  have hz := zeroHom_heq
    (p_coordinate (i := -1) (n := 1) (by norm_num [chainRank]))
    (p_coordinate (i := -2) (n := 0) (by norm_num [chainRank]))
  exact h.trans (hp.trans hz)

example :
    ((((homCochainComplex P Q).d (-2) (-1)).hom degreeMinusTwo).v
      1 0 (by omega)).hom (fun _ : Fin 1 => (4 : ℤ)) (0 : Fin 1) = -8 := by
  let K := (cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.obj P
  let f := (((homCochainComplex P Q).d (-2) (-1)).hom degreeMinusTwo).v 1 0 (by omega)
  let dP := K.d 1 (1 + 1)
  let zB := degreeMinusTwo.v (1 + 1) 0 (by omega)
  let zD := degreeMinusTwo.v 1 (0 - 1) (by omega)
  let dQ := Q.d (0 - 1) 0
  have hA : K.X 1 = V 1 :=
    reindexedP_coordinate (by norm_num [chainRank])
  have hB : K.X (1 + 1) = V 0 :=
    reindexedP_coordinate (by norm_num [chainRank])
  have hC : Q.X 0 = V 1 := q_coordinate (by norm_num [coefficientRank])
  have hD : Q.X (0 - 1) = V 1 :=
    q_coordinate (by norm_num [coefficientRank])
  let eA := eqToIso hA
  let eB := eqToIso hB
  let eC := eqToIso hC
  let eD := eqToIso hD
  have hdP : HEq dP ((0 : V 1 ⟶ V 0)) := by
    exact (differential_heq (K := K) rfl (by omega : (1 : ℤ) + 1 = 2)).trans
      reindexed_d_one_two_heq
  have hzB : HEq zB ((0 : V 0 ⟶ V 1)) := by
    exact (cochainComponent_heq degreeMinusTwo (by omega : (1 : ℤ) + 1 = 2)
      rfl (by omega) (by omega)).trans degreeMinusTwo_two_heq
  have hzD : HEq zD (𝟙 (V 1)) := by
    exact (cochainComponent_heq degreeMinusTwo rfl
      (by omega : (0 : ℤ) - 1 = -1) (by omega) (by omega)).trans degreeMinusTwo_one_heq
  have hdQ : HEq dQ ((2 : ℤ) • 𝟙 (V 1)) := by
    exact (differential_heq (K := Q) (by omega : (0 : ℤ) - 1 = -1) rfl).trans
      q_d_neg_one_zero_heq
  have hdPcoord : eA.inv ≫ dP ≫ eB.hom = (0 : V 1 ⟶ V 0) :=
    transportHom_eq_of_heq hA hB dP ((0 : V 1 ⟶ V 0)) hdP
  have hzBcoord : eB.inv ≫ zB ≫ eC.hom = (0 : V 0 ⟶ V 1) :=
    transportHom_eq_of_heq hB hC zB ((0 : V 0 ⟶ V 1)) hzB
  have hzDcoord : eA.inv ≫ zD ≫ eD.hom = 𝟙 (V 1) :=
    transportHom_eq_of_heq hA hD zD (𝟙 (V 1)) hzD
  have hdQcoord : eD.inv ≫ dQ ≫ eC.hom = (2 : ℤ) • 𝟙 (V 1) :=
    transportHom_eq_of_heq hD hC dQ ((2 : ℤ) • 𝟙 (V 1)) hdQ
  have hcoords : eA.inv ≫ f ≫ eC.hom =
      (eA.inv ≫ dP ≫ eB.hom) ≫ (eB.inv ≫ zB ≫ eC.hom) +
        ((-1) : ℤ).negOnePow •
          ((eA.inv ≫ zD ≫ eD.hom) ≫ (eD.inv ≫ dQ ≫ eC.hom)) :=
    (congrArg (fun a : K.X 1 ⟶ Q.X 0 => eA.inv ≫ a ≫ eC.hom)
      (homCochainComplex_d_v P Q (-2) (-1) (by omega) degreeMinusTwo 1 0 (by omega))).trans
        (transportHom_sum_comp eA eB eC eD dP zB zD dQ ((-1) : ℤ).negOnePow)
  have hfunction : (⇑((eA.inv ≫ f ≫ eC.hom).hom)) = (⇑f.hom) :=
    eq_of_heq (transportHom_function_heq hA hC f)
  calc
    f.hom (fun _ : Fin 1 => (4 : ℤ)) (0 : Fin 1) =
        (eA.inv ≫ f ≫ eC.hom).hom (fun _ : Fin 1 => (4 : ℤ)) (0 : Fin 1) :=
      (congrFun (congrFun hfunction (fun _ : Fin 1 => (4 : ℤ))) (0 : Fin 1)).symm
    _ = -8 := by
      rw [hcoords, hdPcoord, hzBcoord, hzDcoord, hdQcoord]
      norm_num [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_zsmul,
        ModuleCat.hom_neg, ModuleCat.hom_zero, ModuleCat.hom_id, ModuleCat.hom_ofHom,
        twiceFirst, secondCoordinate, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply,
        Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.neg_apply, smul_eq_mul]
      rfl

example :
    ((((homCochainComplex P Q).d (-2) (-1)).hom degreeMinusTwo).v
      0 (-1) (by omega)).hom
        (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 5) (0 : Fin 1) = 6 := by
  let K := (cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.obj P
  let f := (((homCochainComplex P Q).d (-2) (-1)).hom degreeMinusTwo).v 0 (-1) (by omega)
  let dP := K.d 0 (0 + 1)
  let zB := degreeMinusTwo.v (0 + 1) (-1) (by omega)
  let zD := degreeMinusTwo.v 0 ((-1) - 1) (by omega)
  let dQ := Q.d ((-1) - 1) (-1)
  have hA : K.X 0 = V 2 :=
    reindexedP_coordinate (by norm_num [chainRank])
  have hB : K.X (0 + 1) = V 1 :=
    reindexedP_coordinate (by norm_num [chainRank])
  have hC : Q.X (-1) = V 1 := q_coordinate (by norm_num [coefficientRank])
  have hD : Q.X ((-1) - 1) = V 0 :=
    q_coordinate (by norm_num [coefficientRank])
  let eA := eqToIso hA
  let eB := eqToIso hB
  let eC := eqToIso hC
  let eD := eqToIso hD
  have hdP : HEq dP (twiceFirst) := by
    exact (differential_heq (K := K) rfl (by omega : (0 : ℤ) + 1 = 1)).trans
      reindexed_d_zero_one_heq
  have hzB : HEq zB (𝟙 (V 1)) := by
    exact (cochainComponent_heq degreeMinusTwo (by omega : (0 : ℤ) + 1 = 1)
      rfl (by omega) (by omega)).trans degreeMinusTwo_one_heq
  have hzD : HEq zD ((0 : V 2 ⟶ V 0)) := by
    exact (cochainComponent_heq degreeMinusTwo rfl
      (by omega : (-1 : ℤ) - 1 = -2) (by omega) (by omega)).trans degreeMinusTwo_zero_heq
  have hdQ : HEq dQ ((0 : V 0 ⟶ V 1)) := by
    have hz := (heq_of_eq q_d_neg_two_neg_one).trans (zeroHom_heq
      (q_coordinate (i := -2) (n := 0) (by norm_num [coefficientRank]))
      (q_coordinate (i := -1) (n := 1) (by norm_num [coefficientRank])))
    exact (differential_heq (K := Q) (by omega : (-1 : ℤ) - 1 = -2) rfl).trans hz
  have hdPcoord : eA.inv ≫ dP ≫ eB.hom = twiceFirst :=
    transportHom_eq_of_heq hA hB dP (twiceFirst) hdP
  have hzBcoord : eB.inv ≫ zB ≫ eC.hom = 𝟙 (V 1) :=
    transportHom_eq_of_heq hB hC zB (𝟙 (V 1)) hzB
  have hzDcoord : eA.inv ≫ zD ≫ eD.hom = (0 : V 2 ⟶ V 0) :=
    transportHom_eq_of_heq hA hD zD ((0 : V 2 ⟶ V 0)) hzD
  have hdQcoord : eD.inv ≫ dQ ≫ eC.hom = (0 : V 0 ⟶ V 1) :=
    transportHom_eq_of_heq hD hC dQ ((0 : V 0 ⟶ V 1)) hdQ
  have hcoords : eA.inv ≫ f ≫ eC.hom =
      (eA.inv ≫ dP ≫ eB.hom) ≫ (eB.inv ≫ zB ≫ eC.hom) +
        ((-1) : ℤ).negOnePow •
          ((eA.inv ≫ zD ≫ eD.hom) ≫ (eD.inv ≫ dQ ≫ eC.hom)) :=
    (congrArg (fun a : K.X 0 ⟶ Q.X (-1) => eA.inv ≫ a ≫ eC.hom)
      (homCochainComplex_d_v P Q (-2) (-1) (by omega) degreeMinusTwo 0 (-1) (by omega))).trans
        (transportHom_sum_comp eA eB eC eD dP zB zD dQ ((-1) : ℤ).negOnePow)
  have hfunction : (⇑((eA.inv ≫ f ≫ eC.hom).hom)) = (⇑f.hom) :=
    eq_of_heq (transportHom_function_heq hA hC f)
  calc
    f.hom (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 5) (0 : Fin 1) =
        (eA.inv ≫ f ≫ eC.hom).hom (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 5) (0 : Fin 1) :=
      (congrFun (congrFun hfunction
        (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 5)) (0 : Fin 1)).symm
    _ = 6 := by
      rw [hcoords, hdPcoord, hzBcoord, hzDcoord, hdQcoord]
      norm_num [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_zsmul,
        ModuleCat.hom_neg, ModuleCat.hom_zero, ModuleCat.hom_id, ModuleCat.hom_ofHom,
        twiceFirst, secondCoordinate, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply,
        Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.neg_apply, smul_eq_mul]

example :
    ((((homCochainComplex P Q).d (-1) 0).hom degreeMinusOne).v
      0 0 (by omega)).hom
        (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 5) (0 : Fin 1) = 16 := by
  let K := (cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.obj P
  let f := (((homCochainComplex P Q).d (-1) 0).hom degreeMinusOne).v 0 0 (by omega)
  let dP := K.d 0 (0 + 1)
  let zB := degreeMinusOne.v (0 + 1) 0 (by omega)
  let zD := degreeMinusOne.v 0 (0 - 1) (by omega)
  let dQ := Q.d (0 - 1) 0
  have hA : K.X 0 = V 2 :=
    reindexedP_coordinate (by norm_num [chainRank])
  have hB : K.X (0 + 1) = V 1 :=
    reindexedP_coordinate (by norm_num [chainRank])
  have hC : Q.X 0 = V 1 := q_coordinate (by norm_num [coefficientRank])
  have hD : Q.X (0 - 1) = V 1 :=
    q_coordinate (by norm_num [coefficientRank])
  let eA := eqToIso hA
  let eB := eqToIso hB
  let eC := eqToIso hC
  let eD := eqToIso hD
  have hdP : HEq dP (twiceFirst) := by
    exact (differential_heq (K := K) rfl (by omega : (0 : ℤ) + 1 = 1)).trans
      reindexed_d_zero_one_heq
  have hzB : HEq zB (𝟙 (V 1)) := by
    exact (cochainComponent_heq degreeMinusOne (by omega : (0 : ℤ) + 1 = 1)
      rfl (by omega) (by omega)).trans degreeMinusOne_one_heq
  have hzD : HEq zD (secondCoordinate) := by
    exact (cochainComponent_heq degreeMinusOne rfl
      (by omega : (0 : ℤ) - 1 = -1) (by omega) (by omega)).trans degreeMinusOne_zero_heq
  have hdQ : HEq dQ ((2 : ℤ) • 𝟙 (V 1)) := by
    exact (differential_heq (K := Q) (by omega : (0 : ℤ) - 1 = -1) rfl).trans
      q_d_neg_one_zero_heq
  have hdPcoord : eA.inv ≫ dP ≫ eB.hom = twiceFirst :=
    transportHom_eq_of_heq hA hB dP (twiceFirst) hdP
  have hzBcoord : eB.inv ≫ zB ≫ eC.hom = 𝟙 (V 1) :=
    transportHom_eq_of_heq hB hC zB (𝟙 (V 1)) hzB
  have hzDcoord : eA.inv ≫ zD ≫ eD.hom = secondCoordinate :=
    transportHom_eq_of_heq hA hD zD (secondCoordinate) hzD
  have hdQcoord : eD.inv ≫ dQ ≫ eC.hom = (2 : ℤ) • 𝟙 (V 1) :=
    transportHom_eq_of_heq hD hC dQ ((2 : ℤ) • 𝟙 (V 1)) hdQ
  have hcoords : eA.inv ≫ f ≫ eC.hom =
      (eA.inv ≫ dP ≫ eB.hom) ≫ (eB.inv ≫ zB ≫ eC.hom) +
        (0 : ℤ).negOnePow •
          ((eA.inv ≫ zD ≫ eD.hom) ≫ (eD.inv ≫ dQ ≫ eC.hom)) :=
    (congrArg (fun a : K.X 0 ⟶ Q.X 0 => eA.inv ≫ a ≫ eC.hom)
      (homCochainComplex_d_v P Q (-1) 0 (by omega) degreeMinusOne 0 0 (by omega))).trans
        (transportHom_sum_comp eA eB eC eD dP zB zD dQ (0 : ℤ).negOnePow)
  have hfunction : (⇑((eA.inv ≫ f ≫ eC.hom).hom)) = (⇑f.hom) :=
    eq_of_heq (transportHom_function_heq hA hC f)
  calc
    f.hom (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 5) (0 : Fin 1) =
        (eA.inv ≫ f ≫ eC.hom).hom (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 5) (0 : Fin 1) :=
      (congrFun (congrFun hfunction
        (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 5)) (0 : Fin 1)).symm
    _ = 16 := by
      rw [hcoords, hdPcoord, hzBcoord, hzDcoord, hdQcoord]
      norm_num [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_zsmul,
        ModuleCat.hom_neg, ModuleCat.hom_zero, ModuleCat.hom_id, ModuleCat.hom_ofHom,
        twiceFirst, secondCoordinate, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply,
        Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.neg_apply, smul_eq_mul]

example : UCT.ShortExact :=
  homUniversalCoefficientSequence_shortExact P Q 0 projectiveTerms projectiveImages

example :
    letI := HasExt.standard (ModuleCat.{0} ℤ)
    UCT.X₁ = AddCommGrpCat.of
      (∀ p : ℤ, Ext.{1} (P.homology p) (Q.homology (-1 - p)) 1) := rfl

example : UCT.X₂ =
    AddCommGrpCat.uliftFunctor.{1, 0}.obj ((homCochainComplex P Q).homology 0) := rfl

example : UCT.X₃ = AddCommGrpCat.uliftFunctor.{1, 0}.obj
    (AddCommGrpCat.of (∀ p : ℤ, P.homology p ⟶ Q.homology (0 - p))) := rfl

example :
    (AddCommGrpCat.uliftIntPiIso.{0, 1} (fun _ : ℤ => AddCommGrpCat.of ℤ)).hom
      (ULift.up (fun p : ℤ => p)) (-3) = ULift.up (-3 : ℤ) := rfl

private abbrev sourceMap : P ⟶ P := (3 : ℤ) • 𝟙 P

private abbrev coefficientMap : Q ⟶ Q := (-1 : ℤ) • 𝟙 Q

private lemma reindexedSourceMap_f (i : ℤ) :
    ((cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.map sourceMap).f i =
      (3 : ℤ) • 𝟙 (P.X (-i)) := rfl

private lemma coefficientMap_f (i : ℤ) :
    coefficientMap.f i = (-1 : ℤ) • 𝟙 (Q.X i) := rfl

example :
    ((((homCochainComplexMap sourceMap coefficientMap).f (-1)).hom degreeMinusOne).v
      0 (-1) (by omega)).hom
        (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 5) (0 : Fin 1) = -15 := by
  let K := (cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.obj P
  let f := (((homCochainComplexMap sourceMap coefficientMap).f (-1)).hom degreeMinusOne).v
    0 (-1) (by omega)
  let a := ((cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.map sourceMap).f 0
  let z := degreeMinusOne.v 0 (-1) (by omega)
  let b := coefficientMap.f (-1)
  have hA : K.X 0 = V 2 := reindexedP_coordinate (by norm_num [chainRank])
  have hB : Q.X (-1) = V 1 := q_coordinate (by norm_num [coefficientRank])
  let eA := eqToIso hA
  let eB := eqToIso hB
  have ha : HEq a ((3 : ℤ) • 𝟙 (V 2)) :=
    (heq_of_eq (reindexedSourceMap_f 0)).trans
      (smulId_heq (p_coordinate (i := -0) (n := 2) (by norm_num [chainRank])) 3)
  have hz : HEq z secondCoordinate := degreeMinusOne_zero_heq
  have hb : HEq b ((-1 : ℤ) • 𝟙 (V 1)) :=
    (heq_of_eq (coefficientMap_f (-1))).trans (smulId_heq hB (-1))
  have hacoord : eA.inv ≫ a ≫ eA.hom = (3 : ℤ) • 𝟙 (V 2) :=
    transportHom_eq_of_heq hA hA a ((3 : ℤ) • 𝟙 (V 2)) ha
  have hzcoord : eA.inv ≫ z ≫ eB.hom = secondCoordinate :=
    transportHom_eq_of_heq hA hB z secondCoordinate hz
  have hbcoord : eB.inv ≫ b ≫ eB.hom = (-1 : ℤ) • 𝟙 (V 1) :=
    transportHom_eq_of_heq hB hB b ((-1 : ℤ) • 𝟙 (V 1)) hb
  have hcoords : eA.inv ≫ f ≫ eB.hom =
      (eA.inv ≫ a ≫ eA.hom) ≫ (eA.inv ≫ z ≫ eB.hom) ≫
        (eB.inv ≫ b ≫ eB.hom) :=
    (congrArg (fun k : K.X 0 ⟶ Q.X (-1) => eA.inv ≫ k ≫ eB.hom)
      (homCochainComplexMap_v sourceMap coefficientMap (-1) 0 (-1) (by omega)
        degreeMinusOne)).trans (transportHom_triple_comp eA eB a z b)
  have hfunction : (⇑((eA.inv ≫ f ≫ eB.hom).hom)) = (⇑f.hom) :=
    eq_of_heq (transportHom_function_heq hA hB f)
  calc
    f.hom (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 5) (0 : Fin 1) =
        (eA.inv ≫ f ≫ eB.hom).hom
          (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 5) (0 : Fin 1) :=
      (congrFun (congrFun hfunction
        (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 5)) (0 : Fin 1)).symm
    _ = -15 := by
      rw [hcoords, hacoord, hzcoord, hbcoord]
      norm_num [ModuleCat.hom_comp, ModuleCat.hom_zsmul, ModuleCat.hom_neg,
        ModuleCat.hom_id, ModuleCat.hom_ofHom, secondCoordinate,
        LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Pi.smul_apply, Pi.mul_apply, Pi.neg_apply, smul_eq_mul]
      rfl

private abbrev uctMap : UCT ⟶ UCT :=
  homUniversalCoefficientSequenceMap sourceMap coefficientMap 0
    projectiveTerms projectiveImages projectiveTerms projectiveImages

private lemma homologyEndomorphism_heq
    {K : CochainComplex (ModuleCat.{0} ℤ) ℤ} (f : K ⟶ K)
    {i j : ℤ} (h : i = j) :
    HEq (HomologicalComplex.homologyMap f i) (HomologicalComplex.homologyMap f j) := by
  subst j
  rfl

example : uctMap.τ₂ = AddCommGrpCat.uliftFunctor.{1, 0}.map
    (HomologicalComplex.homologyMap (homCochainComplexMap sourceMap coefficientMap) 0) :=
  homUniversalCoefficientSequenceMap_τ₂ sourceMap coefficientMap 0
    projectiveTerms projectiveImages projectiveTerms projectiveImages

example (e : UCT.X₁) :
    letI := HasExt.standard (ModuleCat.{0} ℤ)
    uctMap.τ₁ e (-1) =
      ((Ext.mk₀ (HomologicalComplex.homologyMap sourceMap (-1))).comp (e (-1))
        (zero_add 1)).comp (Ext.mk₀ (HomologicalComplex.homologyMap coefficientMap 0))
          (add_zero 1) := by
  letI : HasExt.{1} (ModuleCat.{0} ℤ) := HasExt.standard (ModuleCat.{0} ℤ)
  have postComp_heq {A B B' : ModuleCat.{0} ℤ} (hB : B = B')
      (x : Ext.{1} A B 1) (y : Ext.{1} A B' 1) (hxy : HEq x y)
      (f : B ⟶ B) (g : B' ⟶ B') (hfg : HEq f g) :
      HEq (x.comp (Ext.mk₀ f) (add_zero 1))
        (y.comp (Ext.mk₀ g) (add_zero 1)) := by
    subst B'
    cases hxy
    cases hfg
    rfl
  have hdegree : (0 : ℤ) - 1 - (-1) = 0 := by omega
  have h := homUniversalCoefficientSequenceMap_τ₁_apply sourceMap coefficientMap 0
    projectiveTerms projectiveImages projectiveTerms projectiveImages e (-1)
  have hobject : Q.homology ((0 : ℤ) - 1 - (-1)) = Q.homology 0 :=
    congrArg (fun j : ℤ => HomologicalComplex.homology Q j) hdegree
  have hmap := homologyEndomorphism_heq coefficientMap hdegree
  have hpost := postComp_heq hobject
    ((Ext.mk₀ (HomologicalComplex.homologyMap sourceMap (-1))).comp (e (-1)) (zero_add 1))
    ((Ext.mk₀ (HomologicalComplex.homologyMap sourceMap (-1))).comp (e (-1)) (zero_add 1))
    HEq.rfl
    (HomologicalComplex.homologyMap coefficientMap ((0 : ℤ) - 1 - (-1)))
    (HomologicalComplex.homologyMap coefficientMap 0) hmap
  exact h.trans (eq_of_heq hpost)

example (k : UCT.X₃) :
    uctMap.τ₃ k = ULift.up (fun p : ℤ =>
      HomologicalComplex.homologyMap sourceMap p ≫ k.down p ≫
        HomologicalComplex.homologyMap coefficientMap (0 - p)) := by
  simpa only [uctMap] using homUniversalCoefficientSequenceMap_τ₃_apply sourceMap coefficientMap 0
    projectiveTerms projectiveImages projectiveTerms projectiveImages k

example (k : UCT.X₃) :
    (uctMap.τ₃ k).down 0 = HomologicalComplex.homologyMap sourceMap 0 ≫ k.down 0 ≫
      HomologicalComplex.homologyMap coefficientMap 0 := by
  have h := homUniversalCoefficientSequenceMap_τ₃_apply sourceMap coefficientMap 0
    projectiveTerms projectiveImages projectiveTerms projectiveImages k
  exact congrArg (fun z : UCT.X₃ => z.down 0) h

section EndpointRepresentatives

local instance : HasExt.{1} (ModuleCat.{0} ℤ) := HasExt.standard (ModuleCat.{0} ℤ)

example :
    (homUctImagesCohomologyIso P Q (-1) 0 (by omega) projectiveImages).hom ≫
      (homUctProductPresentation P (fun p => Q.homology (-1 - p))).g ≫
      (homUniversalCoefficientSequenceEngine P Q 0 projectiveTerms projectiveImages).f =
        AddCommGrpCat.uliftFunctor.{1, 0}.map
          (HomologicalComplex.homologyMap (homCyclesSequence P Q).f 0) := by
  simpa using homUniversalCoefficientSequenceEngine_left_representative
    P Q 0 projectiveTerms projectiveImages

example :
    let hZ : ∀ p : ℤ, Projective (P.cycles p) :=
      projectiveCycles
    (homUniversalCoefficientSequenceEngine P Q 0 projectiveTerms projectiveImages).g ≫
      homUctHomKernelInclusion P (fun p => Q.homology (0 - p)) =
        AddCommGrpCat.uliftFunctor.{1, 0}.map
          (HomologicalComplex.homologyMap (homCyclesSequence P Q).g 0) ≫
            (homUctCyclesCohomologyIso P Q 0 hZ).hom := by
  simpa using homUniversalCoefficientSequenceEngine_right_representative
    P Q 0 projectiveTerms projectiveImages

end EndpointRepresentatives

section TripledEndpoints

local instance : HasExt.{1} (ModuleCat.{0} ℤ) := HasExt.standard (ModuleCat.{0} ℤ)

private abbrev firstCoordinate : V 2 ⟶ V 1 :=
  ModuleCat.ofHom
    { toFun x _ := x 0
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

private abbrev thirdId : V 1 ⟶ V 1 := (3 : ℤ) • 𝟙 (V 1)

private abbrev threeFirst : V 2 ⟶ V 1 := firstCoordinate ≫ thirdId

private abbrev chainStepThree (p : ℤ) : chainTerm (p + 1) ⟶ chainTerm p :=
  if h : p = -1 then by subst p; exact threeFirst else 0

private abbrev coefficientStepThree (q : ℤ) : coefficientTerm q ⟶ coefficientTerm (q + 1) :=
  if h : q = -1 then by subst q; exact thirdId else 0

private lemma chainStepThree_square (p : ℤ) :
    chainStepThree (p + 1) ≫ chainStepThree p = 0 := by
  by_cases h : p = -1
  · subst p
    change (0 : V 0 ⟶ V 2) ≫ threeFirst = 0
    exact CategoryTheory.Limits.zero_comp
  · have hs : chainStepThree p = 0 := dite_eq_right h
    rw [hs]
    exact CategoryTheory.Limits.comp_zero

private lemma coefficientStepThree_square (q : ℤ) :
    coefficientStepThree q ≫ coefficientStepThree (q + 1) = 0 := by
  by_cases h : q = -1
  · subst q
    change thirdId ≫ (0 : V 1 ⟶ V 0) = 0
    exact CategoryTheory.Limits.comp_zero
  · have hs : coefficientStepThree q = 0 := dite_eq_right h
    rw [hs]
    exact CategoryTheory.Limits.zero_comp

private abbrev PThree : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  ChainComplex.of chainTerm chainStepThree chainStepThree_square

private abbrev QThree : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of coefficientTerm coefficientStepThree coefficientStepThree_square

private lemma pThree_d_zero_neg_one : PThree.d 0 (-1) = threeFirst := by
  let statement (i : ℤ) : Prop := HEq (PThree.d i (-1)) threeFirst
  have hstep : HEq (chainStepThree (-1)) threeFirst := by
    simp only [chainStepThree, dite_eq_left]
    rfl
  have hbase : statement ((-1 : ℤ) + 1) :=
    (heq_of_eq (ChainComplex.of_d chainTerm chainStepThree (-1))).trans hstep
  exact eq_of_heq (Eq.mp (congrArg statement (by omega : (-1 : ℤ) + 1 = 0)) hbase)

private lemma qThree_d_neg_one_zero : QThree.d (-1) 0 = thirdId := by
  let statement (j : ℤ) : Prop := HEq (QThree.d (-1) j) thirdId
  have hstep : HEq (coefficientStepThree (-1)) thirdId := by
    simp only [coefficientStepThree, dite_eq_left]
    rfl
  have hbase : statement ((-1 : ℤ) + 1) :=
    (heq_of_eq (CochainComplex.of_d coefficientTerm coefficientStepThree (-1))).trans hstep
  exact eq_of_heq (Eq.mp (congrArg statement (by omega : (-1 : ℤ) + 1 = 0)) hbase)

private lemma projectiveTermsThree (p : ℤ) : Projective (PThree.X p) :=
  ModuleCat.projective_of_free (Pi.basisFun ℤ (Fin (chainRank p)))

private lemma projectiveImagesThree (p : ℤ) :
    Projective (Abelian.image (PThree.d p (p - 1))) := by
  let f := PThree.d p (p - 1)
  obtain ⟨r, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid
    (Pi.basisFun ℤ (Fin (chainRank (p - 1)))) f.hom.range
  let e : Abelian.image f ≅ ModuleCat.of ℤ f.hom.range :=
    Abelian.imageIsoImage f ≪≫ ModuleCat.imageIsoRange f
  exact Projective.of_iso e.symm (ModuleCat.projective_of_free b)

private lemma projectiveCyclesThree (p : ℤ) : Projective (PThree.cycles p) := by
  let _ : Projective (PThree.X p) := projectiveTermsThree p
  have hnext : (ComplexShape.down ℤ).next p = p - 1 :=
    (ComplexShape.down ℤ).next_eq' (ComplexShape.down_mk p (p - 1) (by omega))
  let _ : Projective (Abelian.image (PThree.d p ((ComplexShape.down ℤ).next p))) :=
    Eq.mpr (congrArg (fun j : ℤ => Projective (Abelian.image (PThree.d p j))) hnext)
      (projectiveImagesThree p)
  exact HomologicalComplex.projective_cycles PThree p

private abbrev UCTThree :=
  homUniversalCoefficientSequence PThree QThree 0 projectiveTermsThree projectiveImagesThree

private lemma thirdId_apply (x : Fin 1 → ℤ) (i : Fin 1) : thirdId.hom x i = 3 * x i := by
  simp only [thirdId, ModuleCat.hom_zsmul, ModuleCat.hom_id, LinearMap.smul_apply,
    LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]

private lemma thirdId_injective : Function.Injective thirdId.hom := by
  intro x y h
  funext i
  have hc : (3 : ℤ) * x i = 3 * y i :=
    (thirdId_apply x i).symm.trans ((congrFun h i).trans (thirdId_apply y i))
  exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) hc

private instance : Mono thirdId := (ModuleCat.mono_iff_injective thirdId).mpr thirdId_injective

private lemma firstCoordinate_kernel_zero : kernel.ι threeFirst ≫ firstCoordinate = 0 := by
  apply (cancel_mono thirdId).1
  exact ((Category.assoc (kernel.ι threeFirst) firstCoordinate thirdId).trans
    (kernel.condition threeFirst)).trans
      (CategoryTheory.Limits.zero_comp (f := thirdId)).symm

private abbrev firstCochainThreeFamily (r : ℤ) : PThree.X (-r) ⟶ QThree.X (r + 0) :=
  if h : r = 0 then by subst r; exact firstCoordinate else 0

private abbrev secondCochainThreeFamily (r : ℤ) : PThree.X (-r) ⟶ QThree.X (r + 0) :=
  if h : r = 0 then by subst r; exact secondCoordinate else 0

private abbrev firstCochainThree :=
  (homCochainPiEquiv PThree QThree 0).symm firstCochainThreeFamily

private abbrev secondCochainThree :=
  (homCochainPiEquiv PThree QThree 0).symm secondCochainThreeFamily

private abbrev HomThree := homCochainComplex PThree QThree

private lemma rankZero_hom_ext (n r : ℤ)
    (hr : chainRank (-r) = 0 ∨ coefficientRank (r + n) = 0)
    (f g : PThree.X (-r) ⟶ QThree.X (r + n)) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rcases hr with hr | hr
  · have hx : x = 0 := by
      funext i
      exact Fin.elim0 (Fin.cast hr i)
    rw [hx, map_zero, map_zero]
  · funext i
    exact Fin.elim0 (Fin.cast hr i)

private lemma homThreeDegreeOne_subsingleton : Subsingleton (HomThree.X 1) := by
  refine ⟨fun f g => (homCochainPiEquiv PThree QThree 1).injective ?_⟩
  funext r
  apply rankZero_hom_ext
  by_cases hr0 : r = 0
  · right
    simp [coefficientRank, hr0]
  · by_cases hr1 : r = 1
    · right
      simp [coefficientRank, hr1]
    · left
      have h0 : -r ≠ 0 := by omega
      have h1 : -r ≠ -1 := by omega
      simp [chainRank, h0, h1]

private lemma homThreeDegreeZero_ext (f g : HomThree.X 0)
    (h : homCochainPiEquiv PThree QThree 0 f 0 =
      homCochainPiEquiv PThree QThree 0 g 0) : f = g := by
  apply (homCochainPiEquiv PThree QThree 0).injective
  funext r
  by_cases hr0 : r = 0
  · subst r
    exact h
  · apply rankZero_hom_ext
    by_cases hr1 : r = 1
    · right
      simp [coefficientRank, hr1]
    · left
      have h0 : -r ≠ 0 := by omega
      have h1 : -r ≠ -1 := by omega
      simp [chainRank, h0, h1]

private lemma homThree_d_zero_one : HomThree.d 0 1 = 0 := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  exact homThreeDegreeOne_subsingleton.elim _ _

private lemma upInt_next_zero : (ComplexShape.up ℤ).next 0 = 1 :=
  (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 0 1 rfl)

private lemma upInt_prev_zero : (ComplexShape.up ℤ).prev 0 = -1 :=
  (ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (-1) 0 (by omega))

private abbrev homThreeCycleLift : HomThree.X 0 ⟶ HomThree.cycles 0 :=
  HomThree.liftCycles (𝟙 (HomThree.X 0)) 1 upInt_next_zero
    (by rw [homThree_d_zero_one]; simp)

private lemma homThreeCycleLift_i :
    homThreeCycleLift ≫ HomThree.iCycles 0 = 𝟙 (HomThree.X 0) :=
  HomThree.liftCycles_i (𝟙 (HomThree.X 0)) 1 upInt_next_zero
    (by rw [homThree_d_zero_one]; simp)

private abbrev homThreeClass : HomThree.X 0 ⟶ HomThree.homology 0 :=
  homThreeCycleLift ≫ HomThree.homologyπ 0

private abbrev firstClassThree : HomThree.homology 0 := homThreeClass firstCochainThree

private abbrev secondClassThree : HomThree.homology 0 := homThreeClass secondCochainThree

private abbrev coordinateUnit (i : Fin 2) : Fin 2 → ℤ := Pi.single i 1

private def homThreeCoordinate (i : Fin 2) : HomThree.X 0 →+ ℤ :=
  AddMonoidHom.mk'
    (fun z => ((homCochainPiEquiv PThree QThree 0 z 0).hom (coordinateUnit i)) 0)
    (by
      intro z z'
      simp only [map_add, Pi.add_apply, ModuleCat.hom_add, LinearMap.add_apply])

private abbrev homThreeResidue (i : Fin 2) :
    HomThree.X 0 ⟶ AddCommGrpCat.of (ZMod 3) :=
  AddCommGrpCat.ofHom ((Int.castRingHom (ZMod 3)).toAddMonoidHom.comp (homThreeCoordinate i))

private lemma threeFirst_zsmul : threeFirst = (3 : ℤ) • firstCoordinate := by
  simp only [threeFirst, thirdId, Preadditive.comp_zsmul, Category.comp_id]

private lemma homThree_d_coordinate (z : HomThree.X (-1)) :
    homCochainPiEquiv PThree QThree 0 ((HomThree.d (-1) 0).hom z) 0 =
      (3 : ℤ) • (firstCoordinate ≫ homCochainPiEquiv PThree QThree (-1) z 1 +
        homCochainPiEquiv PThree QThree (-1) z 0) := by
  have h := homCochainComplex_d_v PThree QThree (-1) 0 (by omega) z 0 0 (by omega)
  change (((HomThree.d (-1) 0).hom z).v 0 0 (by omega)) =
    PThree.d 0 (-1) ≫ z.v 1 0 (by omega) +
      (0 : ℤ).negOnePow • (z.v 0 (-1) (by omega) ≫ QThree.d (-1) 0) at h
  have hs : (0 : ℤ).negOnePow = 1 := by decide
  rw [pThree_d_zero_neg_one, qThree_d_neg_one_zero, hs, one_smul,
    threeFirst_zsmul, thirdId, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.comp_id] at h
  simpa only [homCochainPiEquiv_apply, zsmul_add] using h

private lemma homThree_d_residue (i : Fin 2) :
    HomThree.d (-1) 0 ≫ homThreeResidue i = 0 := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  change (((homCochainPiEquiv PThree QThree 0 ((HomThree.d (-1) 0).hom z) 0).hom
    (coordinateUnit i)) 0 : ZMod 3) = 0
  rw [homThree_d_coordinate]
  simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_mul]
  norm_num

private lemma homThree_d_class : HomThree.d (-1) 0 ≫ homThreeClass = 0 := by
  have hc : HomThree.d (-1) 0 ≫ homThreeCycleLift = HomThree.toCycles (-1) 0 := by
    apply (cancel_mono (HomThree.iCycles 0)).1
    simp only [Category.assoc, homThreeCycleLift_i, Category.comp_id,
      HomologicalComplex.toCycles_i]
  exact (Category.assoc (HomThree.d (-1) 0) homThreeCycleLift
    (HomThree.homologyπ 0)).symm.trans
      ((congrArg (fun f => f ≫ HomThree.homologyπ 0) hc).trans
        (HomThree.toCycles_comp_homologyπ (-1) 0))

private lemma homThree_residue_boundary (i : Fin 2) :
    (HomThree.sc 0).toCycles ≫ (HomThree.iCycles 0 ≫ homThreeResidue i) = 0 := by
  change (HomThree.sc 0).toCycles ≫
    ((HomThree.sc 0).iCycles ≫ homThreeResidue i) = 0
  rw [← Category.assoc, ShortComplex.toCycles_i]
  change HomThree.d ((ComplexShape.up ℤ).prev 0) 0 ≫ homThreeResidue i = 0
  rw [upInt_prev_zero]
  exact homThree_d_residue i

private abbrev homThreeDecoder (i : Fin 2) :
    HomThree.homology 0 ⟶ AddCommGrpCat.of (ZMod 3) :=
  (HomThree.sc 0).descHomology (HomThree.iCycles 0 ≫ homThreeResidue i)
    (homThree_residue_boundary i)

private lemma homThreeClass_decoder (i : Fin 2) :
    homThreeClass ≫ homThreeDecoder i = homThreeResidue i := by
  change (homThreeCycleLift ≫ (HomThree.sc 0).homologyπ) ≫
    (HomThree.sc 0).descHomology _ _ = homThreeResidue i
  rw [Category.assoc, ShortComplex.π_descHomology, ← Category.assoc]
  exact (congrArg (fun f => f ≫ homThreeResidue i) homThreeCycleLift_i).trans
    (Category.id_comp (homThreeResidue i))

private lemma firstClassThree_decode_zero : homThreeDecoder 0 firstClassThree = 1 := by
  have h := ConcreteCategory.congr_hom (homThreeClass_decoder 0) firstCochainThree
  change homThreeDecoder 0 firstClassThree = homThreeResidue 0 firstCochainThree at h
  exact h.trans (by
    change (((homCochainPiEquiv PThree QThree 0 firstCochainThree 0).hom
      (coordinateUnit 0)) 0 : ZMod 3) = 1
    rw [AddEquiv.apply_symm_apply]
    norm_num [firstCochainThreeFamily, firstCoordinate, coordinateUnit])

private lemma secondClassThree_decode_one : homThreeDecoder 1 secondClassThree = 1 := by
  have h := ConcreteCategory.congr_hom (homThreeClass_decoder 1) secondCochainThree
  change homThreeDecoder 1 secondClassThree = homThreeResidue 1 secondCochainThree at h
  exact h.trans (by
    change (((homCochainPiEquiv PThree QThree 0 secondCochainThree 0).hom
      (coordinateUnit 1)) 0 : ZMod 3) = 1
    rw [AddEquiv.apply_symm_apply]
    norm_num [secondCochainThreeFamily, secondCoordinate, coordinateUnit])

private abbrev firstBoundaryThreeFamily (r : ℤ) :
    PThree.X (-r) ⟶ QThree.X (r + (-1)) :=
  if h : r = 1 then by subst r; exact 𝟙 (V 1) else 0

private abbrev secondBoundaryThreeFamily (r : ℤ) :
    PThree.X (-r) ⟶ QThree.X (r + (-1)) :=
  if h : r = 0 then by subst r; exact secondCoordinate else 0

private abbrev firstBoundaryThree : HomThree.X (-1) :=
  (homCochainPiEquiv PThree QThree (-1)).symm firstBoundaryThreeFamily

private abbrev secondBoundaryThree : HomThree.X (-1) :=
  (homCochainPiEquiv PThree QThree (-1)).symm secondBoundaryThreeFamily

private lemma firstBoundaryThree_d :
    (HomThree.d (-1) 0).hom firstBoundaryThree = (3 : ℤ) • firstCochainThree := by
  apply homThreeDegreeZero_ext
  simp only [homThree_d_coordinate, map_zsmul, AddEquiv.apply_symm_apply,
    firstBoundaryThreeFamily, firstCochainThreeFamily, dite_eq_left,
    dite_eq_right (by decide : (0 : ℤ) ≠ 1), Category.comp_id, add_zero, Pi.smul_apply]

private lemma secondBoundaryThree_d :
    (HomThree.d (-1) 0).hom secondBoundaryThree = (3 : ℤ) • secondCochainThree := by
  apply homThreeDegreeZero_ext
  simp only [homThree_d_coordinate, map_zsmul, AddEquiv.apply_symm_apply,
    secondBoundaryThreeFamily, secondCochainThreeFamily, dite_eq_left,
    dite_eq_right (by decide : (1 : ℤ) ≠ 0), Limits.comp_zero, zero_add, Pi.smul_apply]

private lemma firstClassThree_order : (3 : ℤ) • firstClassThree = 0 := by
  have h := ConcreteCategory.congr_hom homThree_d_class firstBoundaryThree
  change homThreeClass ((HomThree.d (-1) 0).hom firstBoundaryThree) = 0 at h
  rw [firstBoundaryThree_d, map_zsmul] at h
  exact h

private lemma secondClassThree_order : (3 : ℤ) • secondClassThree = 0 := by
  have h := ConcreteCategory.congr_hom homThree_d_class secondBoundaryThree
  change homThreeClass ((HomThree.d (-1) 0).hom secondBoundaryThree) = 0 at h
  rw [secondBoundaryThree_d, map_zsmul] at h
  exact h

private lemma qThree_d_zero_one : QThree.d 0 1 = 0 := by
  simpa only [coefficientStepThree, dite_eq_right (by decide : (0 : ℤ) ≠ -1)] using
    (CochainComplex.of_d coefficientTerm coefficientStepThree 0)

private abbrev qThreeCycleLift : V 1 ⟶ QThree.cycles 0 :=
  QThree.liftCycles (𝟙 (V 1)) 1 upInt_next_zero
    (by rw [qThree_d_zero_one]; simp)

private lemma qThreeCycleLift_i : qThreeCycleLift ≫ QThree.iCycles 0 = 𝟙 (V 1) :=
  QThree.liftCycles_i (𝟙 (V 1)) 1 upInt_next_zero
    (by rw [qThree_d_zero_one]; simp)

private abbrev qThreeClass : V 1 ⟶ QThree.homology 0 :=
  qThreeCycleLift ≫ QThree.homologyπ 0

private abbrev unitOne : Fin 1 → ℤ := fun _ => 1

private abbrev qThreeUnitClass : QThree.homology 0 := qThreeClass unitOne

private def qThreeResidue : V 1 ⟶ ModuleCat.of ℤ (ZMod 3) :=
  ModuleCat.ofHom
    { toFun x := (x 0 : ZMod 3)
      map_add' x y := Int.cast_add (x 0) (y 0)
      map_smul' r x := by
        simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_mul] }

private lemma qThree_d_residue : QThree.d (-1) 0 ≫ qThreeResidue = 0 := by
  rw [qThree_d_neg_one_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (thirdId.hom x 0 : ZMod 3) = 0
  rw [thirdId_apply]
  norm_num

private lemma qThree_residue_boundary :
    (QThree.sc 0).toCycles ≫ (QThree.iCycles 0 ≫ qThreeResidue) = 0 := by
  change (QThree.sc 0).toCycles ≫ ((QThree.sc 0).iCycles ≫ qThreeResidue) = 0
  rw [← Category.assoc, ShortComplex.toCycles_i]
  change QThree.d ((ComplexShape.up ℤ).prev 0) 0 ≫ qThreeResidue = 0
  rw [upInt_prev_zero]
  exact qThree_d_residue

private abbrev qThreeDecoder : QThree.homology 0 ⟶ ModuleCat.of ℤ (ZMod 3) :=
  (QThree.sc 0).descHomology (QThree.iCycles 0 ≫ qThreeResidue) qThree_residue_boundary

private lemma qThreeClass_decoder : qThreeClass ≫ qThreeDecoder = qThreeResidue := by
  change (qThreeCycleLift ≫ (QThree.sc 0).homologyπ) ≫
    (QThree.sc 0).descHomology _ _ = qThreeResidue
  rw [Category.assoc, ShortComplex.π_descHomology, ← Category.assoc]
  exact (congrArg (fun f => f ≫ qThreeResidue) qThreeCycleLift_i).trans
    (Category.id_comp qThreeResidue)

private lemma qThreeUnitClass_decode : qThreeDecoder.hom qThreeUnitClass = 1 := by
  have h := ConcreteCategory.congr_hom qThreeClass_decoder unitOne
  change qThreeDecoder.hom qThreeUnitClass = qThreeResidue.hom unitOne at h
  exact h.trans (by rfl)

private lemma downInt_next_zero : (ComplexShape.down ℤ).next 0 = -1 :=
  (ComplexShape.down ℤ).next_eq' (ComplexShape.down_mk 0 (-1) (by omega))

private abbrev imageFirstThree : Abelian.image threeFirst ⟶ V 1 :=
  (asIso (Abelian.coimageImageComparison threeFirst)).inv ≫
    cokernel.desc (kernel.ι threeFirst) firstCoordinate firstCoordinate_kernel_zero

private lemma coimageProjectionThree :
    Abelian.coimage.π threeFirst ≫ (asIso (Abelian.coimageImageComparison threeFirst)).hom =
      Abelian.factorThruImage threeFirst := by
  apply (cancel_mono (Abelian.image.ι threeFirst)).1
  exact (Category.assoc (Abelian.coimage.π threeFirst)
    (Abelian.coimageImageComparison threeFirst) (Abelian.image.ι threeFirst)).trans
      ((Abelian.coimage_image_factorisation threeFirst).trans
        (Abelian.image.fac threeFirst).symm)

private lemma imageFirstThree_projection :
    Abelian.factorThruImage threeFirst ≫ imageFirstThree = firstCoordinate := by
  simpa only [imageFirstThree, ← coimageProjectionThree, Category.assoc,
    Iso.hom_inv_id_assoc] using
      (cokernel.π_desc (kernel.ι threeFirst) firstCoordinate firstCoordinate_kernel_zero)

private abbrev outgoingImageThree := outgoingImageZeroComplex PThree

private abbrev outgoingImageThreeIso : outgoingImageThree.X 0 ≅ Abelian.image threeFirst :=
  eqToIso (by
    rw [outgoingImageZeroComplex_X, downInt_next_zero, pThree_d_zero_neg_one])

private abbrev imagePhiThree : outgoingImageThree.X 0 ⟶ QThree.X 0 :=
  outgoingImageThreeIso.hom ≫ imageFirstThree

private lemma imagePhiThree_projection :
    ((cyclesComplexProjection (C := ModuleCat.{0} ℤ) (c := ComplexShape.down ℤ)).app
      PThree).f 0 ≫ imagePhiThree = firstCoordinate := by
  change Abelian.factorThruImage (PThree.d 0 ((ComplexShape.down ℤ).next 0)) ≫
    outgoingImageThreeIso.hom ≫ imageFirstThree = firstCoordinate
  dsimp only [outgoingImageThreeIso]
  rw [downInt_next_zero, pThree_d_zero_neg_one]
  simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp] using imageFirstThree_projection

private abbrev ImageHomThree := homCochainComplex outgoingImageThree QThree

private abbrev imagePhiThreeFamily (r : ℤ) :
    outgoingImageThree.X (-r) ⟶ QThree.X (r + 0) :=
  if h : r = 0 then by subst r; exact imagePhiThree else 0

private abbrev imagePhiThreeCochain : ImageHomThree.X 0 :=
  (homCochainPiEquiv outgoingImageThree QThree 0).symm imagePhiThreeFamily

private lemma physicalZero_coordinate
    (A : ChainComplex (ModuleCat.{0} ℤ) ℤ) (B : CochainComplex (ModuleCat.{0} ℤ) ℤ)
    (z : (homCochainComplex A B).X 0) :
    homCochainComponent A B 0 z 0 = homCochainPiEquiv A B 0 z 0 := by
  simp only [homCochainComponent, homCochainPiEquiv_apply,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv, Category.id_comp]

private lemma imagePhiThree_d_zero :
    (ImageHomThree.d 0 1).hom imagePhiThreeCochain = 0 := by
  apply (homCochainPiEquiv outgoingImageThree QThree 1).injective
  funext r
  change (((ImageHomThree.d 0 1).hom imagePhiThreeCochain).v r (r + 1) rfl) = 0
  have h := homCochainComplex_d_v outgoingImageThree QThree 0 1 rfl
    imagePhiThreeCochain r (r + 1) rfl
  have hs :
      ((cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.obj outgoingImageThree).d
        r (r + 1) = 0 := rfl
  rw [hs, Limits.zero_comp, zero_add] at h
  by_cases hr : r = 0
  · subst r
    simpa only [homCochainPiEquiv_symm_v, imagePhiThreeFamily, dite_eq_left,
      qThree_d_zero_one, Limits.comp_zero, smul_zero] using h
  · have hc : imagePhiThreeCochain.v r (r + 1 - 1) (by omega) = 0 := by
      simp only [homCochainPiEquiv_symm_v, imagePhiThreeFamily, dite_eq_right hr,
        Limits.zero_comp]
    simpa only [hc, Limits.zero_comp, smul_zero] using h

private def imagePhiThreeMultiples : AddCommGrpCat.of ℤ ⟶ ImageHomThree.X 0 :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n : ℤ => n • imagePhiThreeCochain)
    (by intro a b; simp only [add_zsmul]))

private lemma imagePhiThreeMultiples_d : imagePhiThreeMultiples ≫ ImageHomThree.d 0 1 = 0 := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro n
  change (ImageHomThree.d 0 1).hom (n • imagePhiThreeCochain) = 0
  rw [map_zsmul, imagePhiThree_d_zero, smul_zero]

private abbrev imagePhiThreeCycleLift : AddCommGrpCat.of ℤ ⟶ ImageHomThree.cycles 0 :=
  ImageHomThree.liftCycles imagePhiThreeMultiples 1 upInt_next_zero imagePhiThreeMultiples_d

private abbrev imagePhiThreeCycle : ImageHomThree.cycles 0 := imagePhiThreeCycleLift (1 : ℤ)

private lemma imagePhiThreeCycle_i :
    ImageHomThree.iCycles 0 imagePhiThreeCycle = imagePhiThreeCochain := by
  have h := ConcreteCategory.congr_hom
    (ImageHomThree.liftCycles_i imagePhiThreeMultiples 1 upInt_next_zero
      imagePhiThreeMultiples_d) (1 : ℤ)
  change ImageHomThree.iCycles 0 imagePhiThreeCycle =
    (1 : ℤ) • imagePhiThreeCochain at h
  simpa only [one_zsmul] using h

private abbrev imagePhiThreeClass : ImageHomThree.homology 0 :=
  ImageHomThree.homologyπ 0 imagePhiThreeCycle

private lemma imagePhiThree_component_zero :
    homCochainComponent outgoingImageThree QThree 0 imagePhiThreeCochain 0 =
      imagePhiThree := by
  simp only [physicalZero_coordinate, AddEquiv.apply_symm_apply,
    imagePhiThreeFamily, dite_eq_left]

private lemma imagePhiThree_pullback :
    (((homCyclesSequence PThree QThree).f).f 0).hom imagePhiThreeCochain =
      firstCochainThree := by
  apply homThreeDegreeZero_ext
  rw [← physicalZero_coordinate, ← physicalZero_coordinate]
  change homCochainComponent PThree QThree 0
    (((homCochainComplexMap
      ((cyclesComplexProjection (C := ModuleCat.{0} ℤ) (c := ComplexShape.down ℤ)).app PThree)
      (𝟙 QThree)).f 0).hom imagePhiThreeCochain) 0 = _
  rw [homCochainComponent_map, imagePhiThree_component_zero]
  simpa only [HomologicalComplex.id_f, Category.comp_id, physicalZero_coordinate,
    AddEquiv.apply_symm_apply, firstCochainThreeFamily, dite_eq_left] using
      imagePhiThree_projection

private lemma imagePhiThree_class_pullback :
    (HomologicalComplex.homologyMap (homCyclesSequence PThree QThree).f 0)
      imagePhiThreeClass = firstClassThree := by
  let f := (homCyclesSequence PThree QThree).f
  have hc : HomologicalComplex.cyclesMap f 0 imagePhiThreeCycle =
      homThreeCycleLift firstCochainThree := by
    apply (AddCommGrpCat.mono_iff_injective (HomThree.iCycles 0)).mp inferInstance
    have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f 0)
      imagePhiThreeCycle
    change HomThree.iCycles 0 (HomologicalComplex.cyclesMap f 0 imagePhiThreeCycle) =
      (f.f 0).hom (ImageHomThree.iCycles 0 imagePhiThreeCycle) at h
    rw [imagePhiThreeCycle_i, imagePhiThree_pullback] at h
    have hi := ConcreteCategory.congr_hom homThreeCycleLift_i firstCochainThree
    change HomThree.iCycles 0 (homThreeCycleLift firstCochainThree) = firstCochainThree at hi
    exact h.trans hi.symm
  have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f 0)
    imagePhiThreeCycle
  change (HomologicalComplex.homologyMap f 0) imagePhiThreeClass =
    HomThree.homologyπ 0 (HomologicalComplex.cyclesMap f 0 imagePhiThreeCycle) at h
  exact h.trans (congrArg (HomThree.homologyπ 0) hc)

private abbrev EngineThree :=
  homUniversalCoefficientSequenceEngine PThree QThree 0 projectiveTermsThree
    projectiveImagesThree

private lemma projectiveOutgoingImageThree (p : ℤ) : Projective (outgoingImageThree.X p) := by
  change Projective (Abelian.image (PThree.d p ((ComplexShape.down ℤ).next p)))
  have hn : (ComplexShape.down ℤ).next p = p - 1 :=
    (ComplexShape.down ℤ).next_eq' (ComplexShape.down_mk p (p - 1) (by omega))
  rw [hn]
  exact projectiveImagesThree p

private abbrev imageHomFamilyThree :=
  (homZeroSourceCohomologyIso outgoingImageThree QThree 0 (by intro i j; rfl)
    projectiveOutgoingImageThree).hom imagePhiThreeClass

private lemma imageHomFamilyThree_zero :
    imageHomFamilyThree 0 = imagePhiThree ≫ qThreeClass := by
  have h := homZeroSourceCohomologyIso_apply outgoingImageThree QThree 0
    (by intro i j; rfl) projectiveOutgoingImageThree imagePhiThreeCycle 0
  have hc : homZeroSourceCycleComponent outgoingImageThree QThree 0
      (by intro i j; rfl) imagePhiThreeCycle 0 = imagePhiThree ≫ qThreeCycleLift := by
    apply (cancel_mono (QThree.iCycles 0)).1
    rw [Category.assoc, qThreeCycleLift_i, Category.comp_id,
      homZeroSourceCycleComponent_i, imagePhiThreeCycle_i]
    exact imagePhiThree_component_zero
  have hs : Int.triangularSign 0 = 1 := by decide
  simpa only [hs, one_smul, hc, qThreeClass, Category.assoc] using h

private lemma imageHomFamilyThree_outside (p : ℤ) (hp : p ≠ 0) : imageHomFamilyThree p = 0 := by
  have hc : homZeroSourceCycleComponent outgoingImageThree QThree 0
      (by intro i j; rfl) imagePhiThreeCycle p = 0 := by
    apply (cancel_mono (QThree.iCycles (0 - p))).1
    rw [homZeroSourceCycleComponent_i, imagePhiThreeCycle_i, Limits.zero_comp]
    have hn : -p ≠ 0 := by omega
    simp only [homCochainComponent, homCochainPiEquiv_symm_v, imagePhiThreeFamily,
      dite_eq_right hn, Limits.zero_comp, Limits.comp_zero]
  have h := homZeroSourceCohomologyIso_apply outgoingImageThree QThree 0
    (by intro i j; rfl) projectiveOutgoingImageThree imagePhiThreeCycle p
  simpa only [hc, Limits.zero_comp, smul_zero] using h

private abbrev positiveBoundaryHomFamilyThree :=
  (homUctImagesCohomologyIso PThree QThree (-1) 0 (by omega) projectiveImagesThree).hom
    (ULift.up imagePhiThreeClass)

private abbrev boundaryImageThreeIso :
    (homUctBoundaryPresentation PThree (-1)).X₁ ≅ outgoingImageThree.X 0 :=
  eqToIso (by
    change Abelian.image (PThree.d 0 (-1)) =
      Abelian.image (PThree.d 0 ((ComplexShape.down ℤ).next 0))
    rw [downInt_next_zero])

private lemma positiveBoundaryHomFamilyThree_minus_one :
    positiveBoundaryHomFamilyThree (-1) =
      ULift.up (boundaryImageThreeIso.hom ≫ imagePhiThree ≫ qThreeClass) := by
  have h := homUctImageProductIso_hom_up PThree QThree (-1) 0 (by omega)
    imageHomFamilyThree (-1)
  change positiveBoundaryHomFamilyThree (-1) =
    ULift.up (boundaryImageThreeIso.hom ≫ imageHomFamilyThree 0 ≫
      eqToHom (by rfl : QThree.homology 0 = QThree.homology 0)) at h
  simpa only [imageHomFamilyThree_zero, eqToHom_refl, Category.comp_id, Category.assoc] using h

private lemma positiveBoundaryHomFamilyThree_outside (p : ℤ) (hp : p ≠ -1) :
    positiveBoundaryHomFamilyThree p = 0 := by
  have h := homUctImageProductIso_hom_up PThree QThree (-1) 0 (by omega)
    imageHomFamilyThree p
  have hz : imageHomFamilyThree (p + 1) = 0 := imageHomFamilyThree_outside _ (by omega)
  change positiveBoundaryHomFamilyThree p = _ at h
  simpa only [hz, Limits.zero_comp, Limits.comp_zero] using h

private abbrev boundaryGeneratorThree : (homUctBoundaryPresentation PThree (-1)).X₁ :=
  (Abelian.factorThruImage (PThree.d 0 (-1))).hom (coordinateUnit 0)

private lemma boundaryImageThree_projection :
    Abelian.factorThruImage (PThree.d 0 (-1)) ≫ boundaryImageThreeIso.hom ≫
      imagePhiThree = firstCoordinate := by
  dsimp only [boundaryImageThreeIso]
  rw [downInt_next_zero]
  simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id] using
    imagePhiThree_projection

private lemma positiveBoundaryHomThree_value :
    (positiveBoundaryHomFamilyThree (-1)).down.hom boundaryGeneratorThree = qThreeUnitClass := by
  rw [positiveBoundaryHomFamilyThree_minus_one]
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f => f ≫ qThreeClass) boundaryImageThree_projection) (coordinateUnit 0)
  change (boundaryImageThreeIso.hom ≫ imagePhiThree ≫ qThreeClass).hom
    boundaryGeneratorThree = qThreeClass.hom (firstCoordinate.hom (coordinateUnit 0)) at h
  exact h.trans (by
    congr 1
    funext i
    norm_num [firstCoordinate, coordinateUnit, unitOne])

private abbrev positiveYonedaFamilyThree : EngineThree.X₁ :=
  (homUctProductPresentation PThree (fun p => QThree.homology (-1 - p))).g
    positiveBoundaryHomFamilyThree

private abbrev positiveYonedaThree : UCTThree.X₁ :=
  fun p => (positiveYonedaFamilyThree p).down

private lemma UCTThree_f_apply (e : UCTThree.X₁) :
    UCTThree.f e = EngineThree.f (fun p => ULift.up (e p)) := rfl

private lemma UCTThree_g_apply (z : UCTThree.X₂) (p : ℤ) :
    (UCTThree.g z).down p = (EngineThree.g z p).down := rfl

private lemma positiveYonedaThree_left :
    UCTThree.f positiveYonedaThree = ULift.up firstClassThree := by
  rw [UCTThree_f_apply]
  have h := ConcreteCategory.congr_hom
    (homUniversalCoefficientSequenceEngine_left_representative PThree QThree 0
      projectiveTermsThree projectiveImagesThree) (ULift.up imagePhiThreeClass)
  change EngineThree.f positiveYonedaFamilyThree =
    ULift.up ((HomologicalComplex.homologyMap (homCyclesSequence PThree QThree).f 0)
      imagePhiThreeClass) at h
  exact h.trans (congrArg ULift.up imagePhiThree_class_pullback)

private lemma positiveYonedaThree_normalization :
    positiveYonedaThree (-1) =
      (homUctBoundaryPresentation_shortExact PThree (-1)).extClass.comp
        (Ext.mk₀ (positiveBoundaryHomFamilyThree (-1)).down) (add_zero 1) := by
  have h := homUctProductPresentation_g_apply PThree
    (fun p => QThree.homology (-1 - p)) positiveBoundaryHomFamilyThree (-1)
  exact congrArg ULift.down h

private lemma positiveYonedaThree_outside (p : ℤ) (hp : p ≠ -1) :
    positiveYonedaThree p = 0 := by
  have h := homUctProductPresentation_g_apply PThree
    (fun p => QThree.homology (-1 - p)) positiveBoundaryHomFamilyThree p
  rw [positiveBoundaryHomFamilyThree_outside p hp] at h
  simpa using congrArg ULift.down h

private def secondInjectionThree : V 1 ⟶ V 2 :=
  ModuleCat.ofHom
    { toFun x i := if i = 1 then x 0 else 0
      map_add' x y := by funext i; split_ifs <;> simp
      map_smul' r x := by funext i; split_ifs <;> simp }

private lemma secondInjectionThree_first : secondInjectionThree ≫ firstCoordinate = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    firstCoordinate, secondInjectionThree]
  norm_num

private lemma secondInjectionThree_cycle : secondInjectionThree ≫ PThree.d 0 (-1) = 0 := by
  rw [pThree_d_zero_neg_one]
  exact (Category.assoc secondInjectionThree firstCoordinate thirdId).symm.trans
    ((congrArg (fun f => f ≫ thirdId) secondInjectionThree_first).trans
      (Limits.zero_comp (f := thirdId)))

private abbrev freeCycleThree : V 1 ⟶ PThree.cycles 0 :=
  PThree.liftCycles secondInjectionThree (-1) downInt_next_zero secondInjectionThree_cycle

private lemma freeCycleThree_i : freeCycleThree ≫ PThree.iCycles 0 = secondInjectionThree :=
  PThree.liftCycles_i secondInjectionThree (-1) downInt_next_zero secondInjectionThree_cycle

private abbrev freeGeneratorThree : PThree.homology 0 :=
  (freeCycleThree ≫ PThree.homologyπ 0).hom unitOne

private abbrev CyclesHomThree := homCochainComplex (cyclesZeroComplex PThree) QThree

private abbrev restrictedSecondCycleThree : CyclesHomThree.cycles 0 :=
  HomologicalComplex.cyclesMap (homCyclesSequence PThree QThree).g 0
    (homThreeCycleLift secondCochainThree)

private abbrev restrictedSecondClassThree : CyclesHomThree.homology 0 :=
  CyclesHomThree.homologyπ 0 restrictedSecondCycleThree

private lemma restrictedSecondClassThree_map :
    HomologicalComplex.homologyMap (homCyclesSequence PThree QThree).g 0 secondClassThree =
      restrictedSecondClassThree := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (homCyclesSequence PThree QThree).g 0)
    (homThreeCycleLift secondCochainThree)
  exact h

private abbrev restrictedSecondComponentThree : PThree.cycles 0 ⟶ QThree.cycles 0 :=
  homZeroSourceCycleComponent (cyclesZeroComplex PThree) QThree 0
    (by intro i j; rfl) restrictedSecondCycleThree 0

private lemma restrictedSecondComponentThree_i :
    restrictedSecondComponentThree ≫ QThree.iCycles 0 = PThree.iCycles 0 ≫ secondCoordinate := by
  have hi := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (homCyclesSequence PThree QThree).g 0)
    (homThreeCycleLift secondCochainThree)
  have hraw := ConcreteCategory.congr_hom homThreeCycleLift_i secondCochainThree
  change HomThree.iCycles 0 (homThreeCycleLift secondCochainThree) = secondCochainThree at hraw
  change CyclesHomThree.iCycles 0 restrictedSecondCycleThree =
    (((homCyclesSequence PThree QThree).g).f 0).hom
      (HomThree.iCycles 0 (homThreeCycleLift secondCochainThree)) at hi
  rw [hraw] at hi
  have h := homZeroSourceCycleComponent_i (cyclesZeroComplex PThree) QThree 0
    (by intro i j; rfl) restrictedSecondCycleThree 0
  rw [hi] at h
  change restrictedSecondComponentThree ≫ QThree.iCycles 0 =
    homCochainComponent (cyclesZeroComplex PThree) QThree 0
      (((homCochainComplexMap
        ((cyclesComplexInclusion (C := ModuleCat.{0} ℤ) (c := ComplexShape.down ℤ)).app PThree)
        (𝟙 QThree)).f 0).hom secondCochainThree) 0 at h
  rw [homCochainComponent_map] at h
  simpa only [HomologicalComplex.id_f, Category.comp_id, physicalZero_coordinate,
    AddEquiv.apply_symm_apply, secondCochainThreeFamily, dite_eq_left] using h

private abbrev rightHomThree : PThree.homology 0 ⟶ QThree.homology 0 :=
  (UCTThree.g (ULift.up secondClassThree)).down 0

private lemma rightHomThree_cycles :
    PThree.homologyπ 0 ≫ rightHomThree =
      restrictedSecondComponentThree ≫ QThree.homologyπ 0 := by
  have h := ConcreteCategory.congr_hom
    (homUniversalCoefficientSequenceEngine_right_representative PThree QThree 0
      projectiveTermsThree projectiveImagesThree) (ULift.up secondClassThree)
  have h0 := congrArg (fun k => (k 0).down) h
  change PThree.homologyπ 0 ≫
    (EngineThree.g (ULift.up secondClassThree) 0).down =
      (homZeroSourceCohomologyIso (cyclesZeroComplex PThree) QThree 0
        (by intro i j; rfl) (fun p => projectiveCyclesThree p)).hom
          (HomologicalComplex.homologyMap (homCyclesSequence PThree QThree).g 0
            secondClassThree) 0 at h0
  rw [← UCTThree_g_apply, restrictedSecondClassThree_map] at h0
  have hc := homZeroSourceCohomologyIso_apply (cyclesZeroComplex PThree) QThree 0
    (by intro i j; rfl) (fun p => projectiveCyclesThree p) restrictedSecondCycleThree 0
  have hs : Int.triangularSign 0 = 1 := by decide
  exact h0.trans (by simpa only [hs, one_smul] using hc)

private lemma restrictedSecondComponentThree_unit :
    restrictedSecondComponentThree.hom (freeCycleThree.hom unitOne) =
      qThreeCycleLift.hom unitOne := by
  apply (ModuleCat.mono_iff_injective (QThree.iCycles 0)).mp inferInstance
  have h := ConcreteCategory.congr_hom restrictedSecondComponentThree_i
    (freeCycleThree.hom unitOne)
  change (QThree.iCycles 0).hom
    (restrictedSecondComponentThree.hom (freeCycleThree.hom unitOne)) =
      secondCoordinate.hom ((PThree.iCycles 0).hom (freeCycleThree.hom unitOne)) at h
  have hp := ConcreteCategory.congr_hom freeCycleThree_i unitOne
  change (PThree.iCycles 0).hom (freeCycleThree.hom unitOne) =
    secondInjectionThree.hom unitOne at hp
  rw [hp] at h
  have hv : secondCoordinate.hom (secondInjectionThree.hom unitOne) = unitOne := by
    funext i
    norm_num [secondCoordinate, secondInjectionThree, unitOne]
  have hq := ConcreteCategory.congr_hom qThreeCycleLift_i unitOne
  change (QThree.iCycles 0).hom (qThreeCycleLift.hom unitOne) = unitOne at hq
  exact (h.trans hv).trans hq.symm

private lemma rightHomThree_value : rightHomThree.hom freeGeneratorThree = qThreeUnitClass := by
  have h := ConcreteCategory.congr_hom rightHomThree_cycles (freeCycleThree.hom unitOne)
  change rightHomThree.hom freeGeneratorThree = QThree.homologyπ 0
    (restrictedSecondComponentThree.hom (freeCycleThree.hom unitOne)) at h
  exact h.trans (congrArg (QThree.homologyπ 0) restrictedSecondComponentThree_unit)

private instance : Mono UCTThree.f :=
  (homUniversalCoefficientSequence_shortExact PThree QThree 0 projectiveTermsThree
    projectiveImagesThree).mono_f

private lemma positiveYonedaThree_nonzero : positiveYonedaThree ≠ 0 := by
  intro he
  have h := congrArg (fun z : UCTThree.X₂ => homThreeDecoder 0 z.down) positiveYonedaThree_left
  rw [he, map_zero, map_zero, firstClassThree_decode_zero] at h
  exact (by decide : (0 : ZMod 3) ≠ 1) h

private lemma positiveYonedaThree_order : (3 : ℤ) • positiveYonedaThree = 0 := by
  apply (AddCommGrpCat.mono_iff_injective UCTThree.f).mp inferInstance
  rw [map_zsmul, positiveYonedaThree_left, map_zero]
  exact congrArg ULift.up firstClassThree_order

private lemma positiveYonedaThree_coordinate_nonzero : positiveYonedaThree (-1) ≠ 0 := by
  intro he
  apply positiveYonedaThree_nonzero
  funext p
  by_cases hp : p = -1
  · subst p
    exact he
  · exact positiveYonedaThree_outside p hp

private lemma firstClassThree_right_zero : UCTThree.g (ULift.up firstClassThree) = 0 := by
  have h := ConcreteCategory.congr_hom UCTThree.zero positiveYonedaThree
  change UCTThree.g (UCTThree.f positiveYonedaThree) = 0 at h
  simpa only [positiveYonedaThree_left] using h

private lemma rightHomThree_order : (3 : ℤ) • rightHomThree = 0 := by
  have hs : (3 : ℤ) • (ULift.up secondClassThree : UCTThree.X₂) = 0 :=
    congrArg ULift.up secondClassThree_order
  have h := (map_zsmul UCTThree.g (3 : ℤ) (ULift.up secondClassThree)).symm.trans
    ((congrArg UCTThree.g hs).trans (map_zero UCTThree.g))
  have h0 := congrArg (fun z : UCTThree.X₃ => z.down 0) h
  exact h0

private lemma rightHomThree_nonzero : rightHomThree ≠ 0 := by
  intro he
  have h := congrArg qThreeDecoder.hom rightHomThree_value
  rw [he] at h
  change qThreeDecoder.hom (0 : QThree.homology 0) = qThreeDecoder.hom qThreeUnitClass at h
  rw [map_zero, qThreeUnitClass_decode] at h
  exact (by decide : (0 : ZMod 3) ≠ 1) h

/-- Both differentials are genuinely multiplication by three on their displayed coordinates. -/
example : PThree.d 0 (-1) = threeFirst ∧ QThree.d (-1) 0 = thirdId ∧
    threeFirst.hom (coordinateUnit 0) 0 = 3 ∧ thirdId.hom unitOne 0 = 3 := by
  refine ⟨pThree_d_zero_neg_one, qThree_d_neg_one_zero, ?_, ?_⟩
  · norm_num [threeFirst, firstCoordinate, thirdId, coordinateUnit,
      ModuleCat.hom_comp, ModuleCat.hom_zsmul, LinearMap.comp_apply]
  · simpa only [unitOne, mul_one] using thirdId_apply unitOne 0

/-- The two independent raw cochain classes have nonzero, order-three residue coordinates. -/
example : homThreeDecoder 0 firstClassThree = 1 ∧
    homThreeDecoder 1 secondClassThree = 1 ∧
    (3 : ℤ) • firstClassThree = 0 ∧ (3 : ℤ) • secondClassThree = 0 ∧
    firstClassThree ≠ 0 ∧ secondClassThree ≠ 0 := by
  refine ⟨firstClassThree_decode_zero, secondClassThree_decode_one,
    firstClassThree_order, secondClassThree_order, ?_, ?_⟩
  · intro he
    have h := firstClassThree_decode_zero
    rw [he, map_zero] at h
    exact (by decide : (0 : ZMod 3) ≠ 1) h
  · intro he
    have h := secondClassThree_decode_one
    rw [he, map_zero] at h
    exact (by decide : (0 : ZMod 3) ≠ 1) h

/-- The specified boundary morphism sends the actual image generator of three to class one. -/
example : (positiveBoundaryHomFamilyThree (-1)).down.hom boundaryGeneratorThree =
      qThreeUnitClass ∧
    qThreeDecoder.hom ((positiveBoundaryHomFamilyThree (-1)).down.hom
      boundaryGeneratorThree) = 1 := by
  refine ⟨positiveBoundaryHomThree_value, ?_⟩
  rw [positiveBoundaryHomThree_value]
  exact qThreeUnitClass_decode

/-- The source is the positive Yoneda pushout, with a nonzero order-three Ext coordinate. -/
example : positiveYonedaThree (-1) =
      (homUctBoundaryPresentation_shortExact PThree (-1)).extClass.comp
        (Ext.mk₀ (positiveBoundaryHomFamilyThree (-1)).down) (add_zero 1) ∧
    positiveYonedaThree (-1) ≠ 0 ∧ (3 : ℤ) • positiveYonedaThree = 0 :=
  ⟨positiveYonedaThree_normalization, positiveYonedaThree_coordinate_nonzero,
    positiveYonedaThree_order⟩

/-- The public right arrow preserves the free generator's second coordinate and kills the first. -/
example : rightHomThree.hom freeGeneratorThree = qThreeUnitClass ∧
    qThreeDecoder.hom (rightHomThree.hom freeGeneratorThree) = 1 ∧
    rightHomThree ≠ 0 ∧ (3 : ℤ) • rightHomThree = 0 ∧
    UCTThree.g (ULift.up firstClassThree) = 0 := by
  refine ⟨rightHomThree_value, ?_, rightHomThree_nonzero, rightHomThree_order,
    firstClassThree_right_zero⟩
  rw [rightHomThree_value]
  exact qThreeUnitClass_decode

/-- Positive and negative Yoneda inputs give residues one and two under the actual left arrow. -/
example : UCTThree.f positiveYonedaThree = ULift.up firstClassThree ∧
    homThreeDecoder 0 (UCTThree.f positiveYonedaThree).down = 1 ∧
    homThreeDecoder 0 (UCTThree.f (-positiveYonedaThree)).down = 2 ∧
    UCTThree.f positiveYonedaThree ≠ UCTThree.f (-positiveYonedaThree) := by
  have hpos : homThreeDecoder 0 (UCTThree.f positiveYonedaThree).down = 1 := by
    rw [positiveYonedaThree_left]
    exact firstClassThree_decode_zero
  have hneg : homThreeDecoder 0 (UCTThree.f (-positiveYonedaThree)).down = 2 := by
    rw [map_neg, positiveYonedaThree_left]
    change homThreeDecoder 0 (-firstClassThree) = 2
    rw [map_neg, firstClassThree_decode_zero]
    decide
  refine ⟨positiveYonedaThree_left, hpos, hneg, ?_⟩
  intro he
  have h := congrArg (fun z : UCTThree.X₂ => homThreeDecoder 0 z.down) he
  rw [hpos, hneg] at h
  exact (by decide : (1 : ZMod 3) ≠ 2) h

end TripledEndpoints







end MathlibExtTest.Algebra.Homology.HomUniversalCoefficient
