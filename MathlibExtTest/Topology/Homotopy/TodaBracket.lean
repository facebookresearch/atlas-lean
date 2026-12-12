/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.TodaBracket
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Tactic

/-! # Diagonal and off-diagonal windings in a Toda bracket

With two-point based source, point intermediate space and diagonal last map into the
torus, the bracket acquires arbitrary diagonal windings, but no off-diagonal windings.
-/
open TodaBracket ContinuousMap FundamentalGroup Topology
noncomputable section

namespace DiagonalTodaTest

private abbrev T := AddCircle (1 : ℝ)

private abbrev P := T × T

private abbrev f : C(Bool, Unit) := .const _ ()

private abbrev g : C(Unit, T) := .const _ 0

private abbrev h : C(T, P) := ⟨fun x ↦ (x, x), continuous_id.prodMk continuous_id⟩

private abbrev O : P := (0, 0)

private abbrev a₀ : NullClass false (g.comp f) := Path.Homotopic.Quotient.refl _

private abbrev b₀ : NullClass () (h.comp g) := Path.Homotopic.Quotient.refl _

private lemma trivial_first : ∀ v : LoopGroup () O, v = 1 := by
  have ss : Subsingleton (Based () O) := ⟨fun a b ↦ Subtype.ext (ContinuousMap.ext fun u ↦ by
    obtain rfl := Subsingleton.elim u (); exact a.property.trans b.property.symm)⟩
  intro v; apply CategoryTheory.End.ext
  obtain ⟨p, he⟩ := Path.Homotopic.Quotient.mk_surjective v.toPath
  have e : p = Path.refl (base () O) := Path.ext (funext fun _ ↦ Subsingleton.elim _ _)
  exact he.symm.trans (congrArg Path.Homotopic.Quotient.mk e)

private lemma hval : value false f g h a₀ b₀ = 1 := by
  apply CategoryTheory.End.ext
  let r := Path.Homotopic.Quotient.refl (base false O)
  change r.trans r = r
  exact Path.Homotopic.Quotient.refl_trans r

private lemma exact_range :
    values false f g h = ((postLoops false 0 h).range : Set (LoopGroup false O)) := by
  rw [double_coset false f g h a₀ b₀, hval]; ext a; rw [DoubleCoset.mem_doubleCoset]
  change (∃ l : LoopGroup false O, l ∈ (preLoops false f O).range ∧
    ∃ r : LoopGroup false O, r ∈ (postLoops false 0 h).range ∧
      (show LoopGroup false O from a) = l * 1 * r) ↔ _
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, _, ⟨u, rfl⟩, e⟩; refine ⟨u, ?_⟩
    simpa only [trivial_first v, (preLoops false f O).map_one, one_mul] using e.symm
  · rintro ⟨u, rfl⟩; exact ⟨1, Subgroup.one_mem _, _, ⟨u, rfl⟩, by simp⟩

private def evalTrue {Z : Type*} [TopologicalSpace Z] (z : Z) : C(Based false z, Z) :=
  ⟨fun m ↦ m.val true, (continuous_eval_const true).comp continuous_subtype_val⟩

private def put {Z : Type*} [TopologicalSpace Z] (z : Z) : C(Z, Based false z) := by
  let m (a : Z) : C(Bool, Z) := ⟨fun b ↦ if b then a else z, continuous_of_discreteTopology⟩
  have cm : Continuous m := ContinuousMap.continuous_of_continuous_uncurry m
    (continuous_prod_of_discrete_right.mpr (by
      intro b; cases b <;> first | exact continuous_const | exact continuous_id))
  exact ⟨fun a ↦ ⟨m a, rfl⟩, cm.subtype_mk _⟩

private abbrev E₁ : C(Based false O, T) := ContinuousMap.fst.comp (evalTrue O)

private abbrev E₂ : C(Based false O, T) := ContinuousMap.snd.comp (evalTrue O)

private def wind (e : C(Based false O, T)) (v : LoopGroup false O) :=
  AddCircle.windingNumber (FundamentalGroup.map e (base false O) v)

private lemma equal_reads (a : LoopGroup false O) (ha : a ∈ values false f g h) :
    wind E₁ a = wind E₂ a := by
  rw [exact_range] at ha; obtain ⟨u, rfl⟩ := ha
  obtain ⟨p, he⟩ := Path.Homotopic.Quotient.mk_surjective u.toPath
  have eu : u = FundamentalGroup.fromPath (.mk p) := CategoryTheory.End.ext he.symm
  rw [eu]; rfl

private def cyclePath (n : ℤ) : Path (base false (0 : T)) (base false (0 : T)) :=
  let eq : base false (0 : T) = put 0 0 := by apply Subtype.ext; ext b; cases b <;> rfl
  ((AddCircle.zsmulLoop 1 0 n).map (put (0 : T)).continuous).cast eq eq

private def cycle (n : ℤ) : LoopGroup false (0 : T) := .fromPath (.mk (cyclePath n))

private lemma read_cycle (n : ℤ) : wind E₁ (postLoops false 0 h (cycle n)) = n := by
  refine Eq.trans ?_ (AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 n)
  apply congrArg AddCircle.windingNumber; apply CategoryTheory.End.ext
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))

example (n : ℤ) : ∃ a ∈ values false f g h, wind E₁ a = n ∧ wind E₂ a = n := by
  let a := postLoops false 0 h (cycle n)
  have mem : a ∈ values false f g h := exact_range ▸ ⟨cycle n, rfl⟩
  exact ⟨a, mem, read_cycle n, (equal_reads a mem).symm.trans (read_cycle n)⟩

-- The ambient torus really has classes away from the diagonal. Evaluate a loop
-- at the nonbase source point; its two coordinate windings can be prescribed.

private def ambientPath (m n : ℤ) : Path (base false O) (base false O) :=
  let eq : base false O = put O O := by apply Subtype.ext; ext b <;> cases b <;> rfl
  (((AddCircle.zsmulLoop 1 0 m).prod (AddCircle.zsmulLoop 1 0 n)).map
    (put O).continuous).cast eq eq

private abbrev ambient (m n : ℤ) : LoopGroup false O := .fromPath (.mk (ambientPath m n))

private lemma read₁ (m n : ℤ) : wind E₁ (ambient m n) = m := by
  refine Eq.trans ?_ (AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 m)
  apply congrArg AddCircle.windingNumber; apply CategoryTheory.End.ext
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))

private lemma read₂ (m n : ℤ) : wind E₂ (ambient m n) = n := by
  refine Eq.trans ?_ (AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 n)
  apply congrArg AddCircle.windingNumber; apply CategoryTheory.End.ext
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))

example (m n : ℤ) : ambient m n ∈ values false f g h ↔ m = n := by
  constructor
  · intro mem; exact (read₁ m n).symm.trans ((equal_reads _ mem).trans (read₂ m n))
  · rintro rfl; rw [exact_range]; refine ⟨cycle m, ?_⟩; apply CategoryTheory.End.ext
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ by
      apply Subtype.ext; apply ContinuousMap.ext; intro b; cases b <;> rfl))

-- Distinct windings also give nonhomotopic actual maps of the reduced suspension.

private def geom (n : ℤ) := pasted false f g h (cyclePath n) (Path.refl _)

private lemma geom_class (n : ℤ) : FundamentalGroup.fromPath (.mk (geom n)) =
    postLoops false 0 h (cycle n) := by
  refine (value_mk false f g h (cyclePath n) (Path.refl _)).symm.trans ?_
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.trans_refl
    ((Path.Homotopic.Quotient.mk (cyclePath n)).map (post false 0 h))

example (m n : ℤ) : (realize false O (geom m)).HomotopicRel (realize false O (geom n))
    {ReducedSuspension.point false} ↔ m = n := by
  constructor
  · intro eq
    have ec := (realize_homotopicRel_iff false O _ _).mp eq
    have eg := congrArg (fun p ↦ wind E₁ (FundamentalGroup.fromPath p)) ec
    have rd (k : ℤ) := (congrArg (wind E₁) (geom_class k)).trans (read_cycle k)
    exact (rd m).symm.trans (eg.trans (rd n))
  · rintro rfl; exact ContinuousMap.HomotopicRel.refl _

-- Nullity of the first composite is a real condition: the identity on two
-- discrete points cannot be homotoped to its marked point.
example : ¬(values false (.id Bool) (.id Bool) (.const Bool ())).Nonempty := by
  intro mem
  obtain ⟨⟨H⟩, _⟩ := (values_nonempty_iff ..).mp mem
  let p := H.toHomotopy.evalAt true
  have eq := TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
  exact Bool.noConfusion (p.source.symm.trans (eq.trans p.target))
end DiagonalTodaTest
