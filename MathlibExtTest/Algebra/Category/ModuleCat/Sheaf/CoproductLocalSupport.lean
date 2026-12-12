/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.Topology.Sheaves.SheafOfFunctions
import MathlibExt.Algebra.Category.ModuleCat.Sheaf.CoproductLocalSupport

/-!
# An infinite coproduct on a discrete space

On the countable discrete space, glue the section of the `n`th summand with value `1`
on the singleton `{n}`. The result has one-entry representatives on the singletons but
cannot come from a single finite-support family of global sections.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace DirectSum SheafOfModules

local instance : TopologicalSpace ℕ := ⊥
local instance : DiscreteTopology ℕ := ⟨rfl⟩

private abbrev X := TopCat.of ℕ
private abbrev J := Opens.grothendieckTopology X
private abbrev U := (⊤ : Opens X)

private def point (n : ℕ) : Opens X := ⟨{n}, isOpen_discrete _⟩
private def intoTop (n : ℕ) : point n ⟶ U := homOfLE le_top

private def rings : (Opens X)ᵒᵖ ⥤ RingCat where
  obj O := RingCat.of (O.unop → ℤ)
  map f := RingCat.ofHom
    { toFun := fun g y ↦ g ⟨y.val, f.unop.le y.property⟩
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  map_id _ := by ext g y; rfl
  map_comp _ _ := by ext g y; rfl

private def R : Sheaf J RingCat :=
  ⟨rings, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget RingCat) rings).mpr
    (TopCat.Presheaf.toType_isSheaf X ℤ)⟩

private abbrev F : ℕ → SheafOfModules.{0} R := fun _ ↦ SheafOfModules.unit R
private abbrev M := (∐ F : SheafOfModules R)
private abbrev coeff (O : (Opens X)ᵒᵖ) := R.obj.obj O

private def localData (n : ℕ) : ⨁ i : ℕ, (F i).val.obj (op (point n)) :=
  DirectSum.lof (coeff (op (point n))) ℕ (fun i ↦ (F i).val.obj (op (point n))) n
    (1 : coeff (op (point n)))

private def piece (n : ℕ) : M.val.obj (op (point n)) :=
  (Sigma.ι F n).val.app _ (1 : coeff (op (point n)))

private theorem pointCover : U ≤ ⨆ n, point n := by
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, rfl⟩

private theorem pointInf {n m : ℕ} (h : n ≠ m) : point n ⊓ point m = ⊥ := by
  ext x
  change (x = n ∧ x = m) ↔ False
  exact ⟨fun ⟨hn, hm⟩ ↦ h (hn.symm.trans hm), False.elim⟩

private abbrev underlying : X.Sheaf AddCommGrpCat := (SheafOfModules.toSheaf R).obj M

private theorem compatible : TopCat.Presheaf.IsCompatible underlying.obj point piece := by
  intro n m
  by_cases h : n = m
  · subst m
    congr 1
  · have ht := TopCat.Sheaf.isTerminalOfEqEmpty underlying (pointInf h)
    let hu := Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj
      (CategoryTheory.forget AddCommGrpCat) _ ht)
    exact hu.uniq _ |>.trans (hu.uniq _).symm

private theorem glued : ∃ s : M.val.obj (op U),
    ∀ n, M.val.map (intoTop n).op s = piece n := by
  obtain ⟨s, hs, _⟩ := underlying.existsUnique_gluing' point U intoTop pointCover piece compatible
  exact ⟨s, hs⟩

private def project (n : ℕ) : M ⟶ SheafOfModules.unit R :=
  Sigma.desc fun i ↦ if i = n then 𝟙 (SheafOfModules.unit R) else 0

private theorem project_piece (n : ℕ) :
    (project n).val.app (op (point n)) (piece n) = (1 : coeff (op (point n))) := by
  have h : Sigma.ι F n ≫ project n = 𝟙 (SheafOfModules.unit R) := by
    simp [project]
  exact congrArg (fun f : F n ⟶ SheafOfModules.unit R ↦
    f.val.app (op (point n)) (1 : coeff (op (point n)))) h

private theorem project_family (O : (Opens X)ᵒᵖ) (n : ℕ)
    (a : ⨁ i : ℕ, (F i).val.obj O) :
    (project n).val.app O (coproductSectionMap F O a) = a n := by
  let p := ((project n).val.app O).hom.comp (coproductSectionMap F O)
  have hp : p = DirectSum.component (coeff O) ℕ (fun i ↦ (F i).val.obj O) n := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    change (project n).val.app O
      (coproductSectionMap F O (DirectSum.lof (coeff O) ℕ (fun i ↦ (F i).val.obj O) i x)) =
      DirectSum.component (coeff O) ℕ (fun i ↦ (F i).val.obj O) n
        (DirectSum.lof (coeff O) ℕ (fun i ↦ (F i).val.obj O) i x)
    have hlof := congrArg (fun y : M.val.obj O ↦ (project n).val.app O y)
      (coproductSectionMap_lof F O i x)
    refine hlof.trans (Eq.trans ?_ (DirectSum.component.of (coeff O)
      (M := fun i ↦ (F i).val.obj O) n i x).symm)
    have h := Sigma.ι_comp_desc (fun i ↦
      if i = n then 𝟙 (SheafOfModules.unit R) else 0) i
    have hx := congrArg (fun f : F i ⟶ SheafOfModules.unit R ↦ f.val.app O x) h
    refine hx.trans ?_
    by_cases hi : i = n
    · subst i
      simp
      rfl
    · simp [hi]
      rfl
  exact LinearMap.congr_fun hp a

example : ∃ s : M.val.obj (op U),
    (∀ n, M.val.map (intoTop n).op s = coproductSectionMap F (op (point n)) (localData n) ∧
      localData n n ≠ 0 ∧ ∀ m, m ≠ n → localData n m = 0) ∧
    ¬ ∃ a : ⨁ i : ℕ, (F i).val.obj (op U), coproductSectionMap F (op U) a = s := by
  obtain ⟨s, hs⟩ := glued
  have one_ne_zero_at (n : ℕ) : (1 : coeff (op (point n))) ≠ 0 := by
    intro h
    exact Int.one_ne_zero (congrFun h ⟨n, rfl⟩)
  refine ⟨s, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · exact (hs n).trans (coproductSectionMap_lof F (op (point n)) n
        (1 : coeff (op (point n)))).symm
    · intro h
      exact one_ne_zero_at n ((DirectSum.lof_apply (coeff (op (point n)))
        (M := fun i ↦ (F i).val.obj (op (point n))) n
        (1 : coeff (op (point n)))).symm.trans h)
    · intro m hm
      exact (DirectSum.component.of (coeff (op (point n)))
        (M := fun i ↦ (F i).val.obj (op (point n))) m n (1 : coeff (op (point n)))).trans
        (dite_eq_right (Ne.symm hm))
  · classical
    rintro ⟨a, ha⟩
    obtain ⟨n, _, hn⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ a.support
    have hz : a n = 0 := DFinsupp.notMem_support_iff.mp hn
    have hread := PresheafOfModules.naturality_apply (project n).val (intoTop n).op s
    rw [hs n, project_piece n, ← ha, project_family, hz, map_zero] at hread
    exact one_ne_zero_at n hread

private theorem project_returned_family (O : (Opens X)ᵒᵖ) (n : ℕ)
    (a : ⨁ i : ℕ, (F i).val.obj O) :
    (project n).val.app O (coproductSectionMap F O a) = a n := by
  let P := fun i ↦ (SheafOfModules.forget R).obj (F i)
  let E := PresheafOfModules.evaluation R.obj O
  let V := fun i ↦ E.obj (P i)
  let p := ((project n).val.app O).hom.comp (coproductSectionMap F O)
  have hp : p = DirectSum.component (coeff O) ℕ (fun i ↦ (F i).val.obj O) n := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    let ιi := DirectSum.lof (coeff O) ℕ (fun i ↦ V i) i
    have hι : ModuleCat.ofHom ιi ≫ (presheafCoproductDirectSumIso F O).inv =
        E.map (Sigma.ι P i) := by
      change ModuleCat.ofHom ιi ≫ (ModuleCat.coprodIsoDirectSum V).inv ≫
        (PreservesCoproduct.iso E P).inv = _
      rw [← Category.assoc, ModuleCat.lof_coprodIsoDirectSum_inv]
      exact ι_comp_sigmaComparison E P i
    have hdesc : Sigma.ι P i ≫ coproductPresheafComparison F = (Sigma.ι F i).val := by
      change Sigma.ι P i ≫ Sigma.desc (fun j ↦ (Sigma.ι F j).val) = _
      exact Sigma.ι_comp_desc _ _
    have hstage := (congrArg (· ≫ (coproductPresheafComparison F).app O) hι).trans
      (congrArg (fun v : P i ⟶ M.val ↦ v.app O) hdesc)
    have hs := congrArg (fun v : (F i).val.obj O ⟶ M.val.obj O ↦ v x) hstage
    change (project n).val.app O (coproductSectionMap F O (ιi x)) =
      DirectSum.component (coeff O) ℕ (fun i ↦ (F i).val.obj O) n (ιi x)
    refine (congrArg ((project n).val.app O) hs).trans (Eq.trans ?_
      (DirectSum.component.of (coeff O) (M := fun i ↦ (F i).val.obj O) n i x).symm)
    have h := Sigma.ι_comp_desc (fun j ↦
      if j = n then 𝟙 (SheafOfModules.unit R) else 0) i
    refine (congrArg (fun v : F i ⟶ SheafOfModules.unit R ↦ v.val.app O x) h).trans ?_
    by_cases hi : i = n
    · subst i
      simp
      rfl
    · simp [hi]
      rfl
  exact LinearMap.congr_fun hp a

-- The covering arrow at 7 carries the finite-support family returned by the local theorem.
example : ∃ (s : M.val.obj (op U)) (S : Sieve U), S ∈ J U ∧
    ∃ (W : Opens X) (g : W ⟶ U) (hW : (7 : X) ∈ W)
      (a : ⨁ i : ℕ, (F i).val.obj (op W)),
      S g ∧ coproductSectionMap F (op W) a = M.val.map g.op s ∧ a 7 ⟨7, hW⟩ = 1 := by
  obtain ⟨s, hs⟩ := glued
  obtain ⟨S, hS, hlocal⟩ := exists_coproductSection_local_directSum F s
  obtain ⟨W, g, hg, hW⟩ := (Opens.mem_grothendieckTopology X).mp hS (7 : X) (Set.mem_univ _)
  obtain ⟨a, ha⟩ := hlocal g hg
  refine ⟨s, S, hS, W, g, hW, a, hg, ha, ?_⟩
  have hread : a 7 = (SheafOfModules.unit R).val.map g.op ((project 7).val.app (op U) s) :=
    (project_returned_family (op W) 7 a).symm.trans
      ((congrArg ((project 7).val.app (op W)) ha).trans
        (PresheafOfModules.naturality_apply (project 7).val g.op s))
  have h₇ := PresheafOfModules.naturality_apply (project 7).val (intoTop 7).op s
  rw [hs 7, project_piece] at h₇
  exact (congrFun hread ⟨7, hW⟩).trans (congrFun h₇ ⟨7, rfl⟩).symm
