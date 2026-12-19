/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Algebra.PontryaginDual.ProjectiveLimit
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! # Characters of the dyadic solenoid

Each circle projects onto the preceding circle by squaring. A coordinate character
at stage n+1 cannot already factor through stage n. Thus the quantifier over stages
in the factorization theorem depends essentially on the character.
-/

open CategoryTheory Opposite Set Function Real
open PontryaginDual
noncomputable section
namespace DyadicCharacterTest
private def tower : ℕᵒᵖ ⥤ CommGrpCat where
  obj _ := CommGrpCat.of Circle
  map {i j} _ := CommGrpCat.ofHom (powMonoidHom (2 ^ (i.unop - j.unop) : ℕ))
  map_id i := by
    apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro z
    change z ^ (2 ^ (i.unop - i.unop) : ℕ) = z; simp
  map_comp {i j k} f g := by
    apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro z
    change z ^ (2 ^ (i.unop - k.unop) : ℕ) =
      (z ^ (2 ^ (i.unop - j.unop) : ℕ)) ^ (2 ^ (j.unop - k.unop) : ℕ)
    have h := leOfHom f.unop; have h' := leOfHom g.unop
    rw [← pow_mul, ← pow_add, show i.unop - j.unop + (j.unop - k.unop) = i.unop - k.unop by omega]
private local instance stageTop (j : ℕᵒᵖ) : TopologicalSpace (tower.obj j) :=
  inferInstanceAs (TopologicalSpace Circle)
private local instance stageGroup (j : ℕᵒᵖ) : @IsTopologicalGroup (tower.obj j) (stageTop j) _ :=
  inferInstanceAs (IsTopologicalGroup Circle)
private lemma arrow {i j : ℕᵒᵖ} (a : i ⟶ j) : Continuous (tower.map a).hom :=
  continuous_pow (2 ^ (i.unop - j.unop) : ℕ)
private def winding (t : ℝ) : Threads tower := by
  refine ⟨fun j ↦ (show Circle from Circle.exp (t / 2 ^ j.unop)), ?_⟩
  intro i j a
  change Circle.exp (t / 2 ^ i.unop) ^ (2 ^ (i.unop - j.unop) : ℕ) = Circle.exp (t / 2 ^ j.unop)
  rw [← Circle.exp_natCast_mul]; congr 1; push_cast
  have he : j.unop + (i.unop - j.unop) = i.unop := Nat.add_sub_of_le (leOfHom a.unop)
  rw [← he, pow_add, he]; field_simp
private lemma onto (j : ℕᵒᵖ) : Surjective (project tower j) := by
  intro z; obtain ⟨t, ht⟩ := Circle.exp_surjective (show Circle from z)
  refine ⟨winding (t * 2 ^ j.unop), ?_⟩; rw [project_apply]
  change Circle.exp (t * 2 ^ j.unop / 2 ^ j.unop) = _
  rwa [mul_div_cancel_right₀ _ (by positivity)]
private def coord (n : ℕ) : PontryaginDual (Threads tower) := project tower (op n)
private lemma gap (n : ℕ) : ¬ ∃ θ : PontryaginDual (tower.obj (op n)),
    PontryaginDual.map (project tower (op n)) θ = coord (n + 1) := by
  rintro ⟨θ, hθ⟩; let x := winding ((2 * π) * 2 ^ n)
  have h₀ : project tower (op n) x = 1 := by
    rw [project_apply]; change Circle.exp ((2 * π) * 2 ^ n / 2 ^ n) = 1
    rw [mul_div_cancel_right₀ _ (by positivity), Circle.exp_two_pi]
  have h₁ : coord (n + 1) x = Circle.exp π := by
    change project tower (op (n + 1)) x = _; rw [project_apply]
    change Circle.exp ((2 * π) * 2 ^ n / 2 ^ (n + 1)) = _; rw [pow_succ]; congr 1; field_simp
  have e := DFunLike.congr_fun hθ x
  change θ (project tower (op n) x) = coord (n + 1) x at e
  rw [h₀, _root_.map_one θ, h₁] at e; exact Circle.exp_pi_ne_one e.symm

example : (∀ χ : PontryaginDual (Threads tower), ∃ (j : ℕᵒᵖ) (θ : PontryaginDual (tower.obj j)),
      PontryaginDual.map (project tower j) θ = χ) ∧
    (∀ n : ℕ, ¬ ∃ θ : PontryaginDual (tower.obj (op n)),
      PontryaginDual.map (project tower (op n)) θ = coord (n + 1)) :=
  ⟨factor_dense tower (@arrow) (fun i ↦ (onto i).denseRange), gap⟩

-- A defect in the very first bonding equation is detected by a product character.
private def broken (j : ℕᵒᵖ) : tower.obj j :=
  if j.unop = 0 then (Circle.exp π : Circle) else (1 : Circle)
example : ∃ η : PontryaginDual (∀ i, tower.obj i),
    (∀ x : Threads tower, η x.val = 1) ∧ η broken ≠ 1 := by
  have bad : broken ∉ Threads tower := by
    intro h
    have e := h (homOfLE (show (0 : ℕ) ≤ 1 by decide)).op
    change (1 : Circle) ^ (2 ^ (1 - 0) : ℕ) = Circle.exp π at e
    exact Circle.exp_pi_ne_one (by simpa using e.symm)
  have sep (i : ℕᵒᵖ) (x y : tower.obj i) (h : x ≠ y) :
      ∃ θ : PontryaginDual (tower.obj i), θ x ≠ θ y := ⟨ContinuousMonoidHom.id Circle, h⟩
  obtain ⟨_, _, _, _, η, _, triv, defect⟩ := separate tower (@arrow) sep bad
  exact ⟨η, triv, defect⟩
end DyadicCharacterTest

namespace DenseStageTest
open Multiplicative
private abbrev R := Multiplicative ℝ
private abbrev Q := Multiplicative ℚ
private def inc : Q →* R := (Rat.castHom ℝ).toAddMonoidHom.toMultiplicative
private def S (i : Fin 2) : Subgroup R := if i = 0 then inc.range else ⊤
private lemma monoS : Monotone S := by
  intro i j h; fin_cases i <;> fin_cases j <;>
    first | exact le_refl _ | exact le_top | contradiction
private def diagram : Fin 2 ⥤ CommGrpCat where
  obj i := CommGrpCat.of (S i)
  map f := CommGrpCat.ofHom (Subgroup.inclusion (monoS (leOfHom f)))
  map_id _ := rfl
  map_comp _ _ := rfl
private local instance top (i : Fin 2) : TopologicalSpace (diagram.obj i) :=
  inferInstanceAs (TopologicalSpace (S i))
private local instance groupT (i : Fin 2) : IsTopologicalGroup (diagram.obj i) :=
  inferInstanceAs (IsTopologicalGroup (S i))
private lemma arr {i j : Fin 2} (a : i ⟶ j) : Continuous (diagram.map a).hom :=
  continuous_subtype_val.subtype_mk _
private def point (q : ℚ) : Threads diagram := by
  let y (i : Fin 2) : S i := ⟨inc (ofAdd q), by simp [S]; split_ifs <;> simp [MonoidHom.mem_range]⟩
  exact ⟨y, fun {_ _} _ ↦ rfl⟩
private lemma dRange (i : Fin 2) : DenseRange (project diagram i) := by
  fin_cases i
  · apply Surjective.denseRange; intro z
    obtain ⟨q, hq⟩ := (show z.val ∈ inc.range from z.property)
    refine ⟨point q.toAdd, ?_⟩; rw [project_apply]; exact Subtype.ext hq
  · have h : DenseRange (fun q : ℚ ↦ (project diagram 1 (point q))) := by
      change Dense (range (fun q : ℚ ↦ (project diagram 1 (point q) : S 1)))
      apply Subtype.dense_iff.mpr
      have sub : range (fun q : ℚ ↦ ofAdd (q : ℝ)) ⊆
          ((↑) : S 1 → R) '' range (fun q : ℚ ↦ (project diagram 1 (point q) : S 1)) := by
        rintro _ ⟨q, rfl⟩; refine ⟨_, mem_range_self q, ?_⟩; rw [project_apply]; rfl
      have d : DenseRange (fun q : ℚ ↦ ofAdd (q : ℝ)) :=
        (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ))
      exact fun x _ ↦ closure_mono sub (d x)
    exact Dense.mono (range_comp_subset_range point (project diagram 1)) h
private lemma not_onto : ¬Surjective (project diagram 1) := by
  intro h
  let z : S 1 := ⟨ofAdd (Real.sqrt 2), by simp [S]⟩
  obtain ⟨x, hx⟩ := h z
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have e : (show S 0 from x.val 0).val = (show S 1 from x.val 1).val :=
    congrArg Subtype.val (x.property f)
  have mem : (show S 0 from x.val 0).val ∈ inc.range := (show S 0 from x.val 0).property
  obtain ⟨q, hq⟩ := mem
  rw [project_apply] at hx
  have eq : ((q.toAdd : ℚ) : ℝ) = Real.sqrt 2 := hq.trans (e.trans (congrArg Subtype.val hx))
  exact irrational_sqrt_two ⟨q.toAdd, eq⟩

-- Density suffices for the algebraic colimit although one stage misses sqrt(2).
example : ¬Surjective (project diagram 1) ∧ Nonempty (CategoryTheory.Limits.IsColimit
    (dualCocone diagram (@arr))) := ⟨not_onto, ⟨isColimit_dual diagram (@arr) dRange⟩⟩
end DenseStageTest
