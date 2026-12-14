/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexLimits
public import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexAcyclicLimit
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Hom complexes and degreewise limit cones

Let \(C\) be preadditive, \(A\) an integer cochain complex, and \(T:J\to\mathrm{CochainComplex}(C,\mathbb Z)\) a
diagram. A cone \(c\) whose evaluation in every degree is a limit induces a limit cone on
\(\mathrm{HomComplex}(A,T_j)\), with point \(\mathrm{HomComplex}(A,c.\mathrm{pt})\).

When \(C\) is abelian and \(T\) is an inverse tower of K-injective complexes whose successor maps have degreewise
sections, the point \(c.\mathrm{pt}\) is K-injective. The exact countable products used in this criterion are
products of abelian groups.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uJ vJ

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (A : CochainComplex C ℤ)
  {J : Type uJ} [Category.{vJ} J] (T : J ⥤ CochainComplex C ℤ)

private def coneTriplet (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n))
    (x : s.pt) (t : Triplet n) : Cone (T ⋙ HomologicalComplex.eval C (.up ℤ) t.q) where
  pt := A.X t.p
  π :=
    { app := fun j => ((s.π.app j).hom x).v t.p t.q t.hpq
      naturality i j f := by
        change (𝟙 (A.X t.p)) ≫ ((s.π.app j).hom x).v t.p t.q t.hpq =
          ((s.π.app i).hom x).v t.p t.q t.hpq ≫ (T.map f).f t.q
        rw [Category.id_comp]
        have h := Cochain.congr_v (ConcreteCategory.congr_hom (s.w f) x) t.p t.q t.hpq
        change ((mapRight A (T.map f)).f n ((s.π.app i).hom x)).v t.p t.q t.hpq =
          ((s.π.app j).hom x).v t.p t.q t.hpq at h
        rw [mapRight_f_v] at h
        exact h.symm }

variable (c : Cone T)
  (hc : ∀ q : ℤ, IsLimit ((HomologicalComplex.eval C (.up ℤ) q).mapCone c))

private def coneLiftCochain (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n))
    (x : s.pt) : Cochain A c.pt n :=
  fun t => (hc t.q).lift (coneTriplet A T n s x t)

private theorem coneLiftCochain_v (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n))
    (x : s.pt) (j : J) (p q : ℤ) (hpq : p + n = q) :
    (coneLiftCochain A T c hc n s x).v p q hpq ≫ (c.π.app j).f q =
      ((s.π.app j).hom x).v p q hpq :=
  (hc q).fac (coneTriplet A T n s x ⟨p, q, hpq⟩) j

private theorem coneLiftCochain_zero (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n)) :
    coneLiftCochain A T c hc n s (0 : s.pt) = 0 := by
  apply Cochain.ext
  intro p q hpq
  apply (hc q).hom_ext
  intro j
  change (coneLiftCochain A T c hc n s 0).v p q hpq ≫ (c.π.app j).f q =
    (0 : Cochain A c.pt n).v p q hpq ≫ (c.π.app j).f q
  simp only [coneLiftCochain_v, map_zero, Cochain.zero_v, zero_comp]

private theorem coneLiftCochain_add (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n))
    (x y : s.pt) :
    coneLiftCochain A T c hc n s (x + y) =
      coneLiftCochain A T c hc n s x + coneLiftCochain A T c hc n s y := by
  apply Cochain.ext
  intro p q hpq
  apply (hc q).hom_ext
  intro j
  change (coneLiftCochain A T c hc n s (x + y)).v p q hpq ≫ (c.π.app j).f q =
    (coneLiftCochain A T c hc n s x + coneLiftCochain A T c hc n s y).v p q hpq ≫
      (c.π.app j).f q
  simp only [Cochain.add_v, Preadditive.add_comp, coneLiftCochain_v, map_add]

private def coneLiftDegree (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n)) :
    s.pt ⟶ (CochainComplex.HomComplex A c.pt).X n :=
  AddCommGrpCat.ofHom
    { toFun := coneLiftCochain A T c hc n s
      map_zero' := coneLiftCochain_zero A T c hc n s
      map_add' := coneLiftCochain_add A T c hc n s }

private theorem coneLiftDegree_fac (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n))
    (j : J) : coneLiftDegree A T c hc n s ≫ (mapRight A (c.π.app j)).f n = s.π.app j := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  apply Cochain.ext
  intro p q hpq
  change ((mapRight A (c.π.app j)).f n (coneLiftCochain A T c hc n s x)).v p q hpq =
    ((s.π.app j).hom x).v p q hpq
  rw [mapRight_f_v, coneLiftCochain_v]

private theorem coneLiftDegree_unique (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n))
    (m : s.pt ⟶ (CochainComplex.HomComplex A c.pt).X n)
    (hm : ∀ j : J, m ≫ (mapRight A (c.π.app j)).f n = s.π.app j) :
    m = coneLiftDegree A T c hc n s := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  apply Cochain.ext
  intro p q hpq
  apply (hc q).hom_ext
  intro j
  change (m.hom x).v p q hpq ≫ (c.π.app j).f q =
    (coneLiftCochain A T c hc n s x).v p q hpq ≫ (c.π.app j).f q
  rw [coneLiftCochain_v]
  have h := Cochain.congr_v (ConcreteCategory.congr_hom (hm j) x) p q hpq
  change ((mapRight A (c.π.app j)).f n (m.hom x)).v p q hpq =
    ((s.π.app j).hom x).v p q hpq at h
  simpa only [mapRight_f_v] using h

private def isLimitMappedDegree (n : ℤ) :
    IsLimit ((HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n).mapCone
      ((functorRight A).mapCone c)) where
  lift s := coneLiftDegree A T c hc n s
  fac s j := coneLiftDegree_fac A T c hc n s j
  uniq s m hm := coneLiftDegree_unique A T c hc n s m hm

/--
For a diagram \(T\) in integer cochain complexes and a cone \(c\) that is limit in each degree, postcomposition
with \(T_j\) gives a limit cone with point \(\mathrm{HomComplex}(A,c.\mathrm{pt})\).
-/
def isLimitMapConeOfEval : IsLimit ((functorRight A).mapCone c) := by
  exact HomologicalComplex.isLimitOfEval _ _ (fun n => isLimitMappedDegree A T c hc n)

section ChosenTargetLimit

variable [HasLimit (T ⋙ functorRight A)]

/--
If the diagram of Hom complexes also has a selected limit, the two limit cones give the canonical isomorphism
\(\mathrm{HomComplex}(A,c.\mathrm{pt})\cong\lim_j\mathrm{HomComplex}(A,T_j)\).
-/
def limitIsoOfEval : CochainComplex.HomComplex A c.pt ≅ limit (T ⋙ functorRight A) :=
  (isLimitMapConeOfEval A T c hc).conePointUniqueUpToIso (limit.isLimit _)

@[reassoc]
theorem limitIsoOfEval_hom_π (j : J) :
    (limitIsoOfEval A T c hc).hom ≫ limit.π (T ⋙ functorRight A) j =
      mapRight A (c.π.app j) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimitMapConeOfEval A T c hc) (limit.isLimit _) j

@[reassoc]
theorem limitIsoOfEval_inv_π (j : J) :
    (limitIsoOfEval A T c hc).inv ≫ mapRight A (c.π.app j) =
      limit.π (T ⋙ functorRight A) j :=
  IsLimit.conePointUniqueUpToIso_inv_comp (isLimitMapConeOfEval A T c hc) (limit.isLimit _) j

end ChosenTargetLimit

end CochainComplex.HomComplex

namespace CochainComplex

open Opposite

variable {C : Type u} [Category.{v} C] [Abelian C]

/--
Let \(C\) be abelian and \(T\) an inverse tower of K-injective integer cochain complexes. If every successor map
has a section in each degree and the cone \(c\) is limit in each degree, then \(c.\mathrm{pt}\) is K-injective.
-/
theorem isKInjective_of_degreewise_limitCone
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (c : Cone T)
    (hc : ∀ n : ℤ, IsLimit ((HomologicalComplex.eval C (.up ℤ) n).mapCone c))
    (hT : ∀ p : ℕ, (T.obj (op p)).IsKInjective)
    (s : ∀ p : ℕ, ∀ n : ℤ, (T.obj (op p)).X n ⟶ (T.obj (op (p + 1))).X n)
    (hs : ∀ p : ℕ, ∀ n : ℤ, s p n ≫ (T.map (homOfLE (Nat.le_succ p)).op).f n = 𝟙 _) :
    c.pt.IsKInjective := by
  apply isKInjective_of_homComplex_acyclic
  intro A hA
  have hstage : ∀ p : ℕ, (CochainComplex.HomComplex A (T.obj (op p))).Acyclic := by
    intro p
    letI := hT p
    exact HomComplex.acyclic_of_isKInjective A (T.obj (op p)) hA
  have hL : (limit (T ⋙ HomComplex.functorRight A)).Acyclic :=
    limit_acyclic_of_degreewise_sections (T ⋙ HomComplex.functorRight A) hstage
      (fun p n => HomComplex.gradedSection A (s p) n)
      (fun p n => HomComplex.towerGradedSection_comp A T s hs p n)
  let e := HomComplex.limitIsoOfEval A T c hc
  intro n
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ n).2
  exact (hL n).isZero_homology.of_iso (HomologicalComplex.homologyMapIso e n)

end CochainComplex
