/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.H2CommutingEvaluation
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCanonicalCoresComparison
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.NormNum

/-!
# A nonzero degree-two evaluation and index-three transfer

For G=ℤ² and trivial integer coefficients, z(g,h)=g₁h₂ is a two-cocycle. Its commuting-pair
class evaluation on the two ordered basis elements is one. Restriction to the first-coordinate
mod-three kernel followed by Cores transfer has detected value three and is nonzero. The
subgroup is genuinely proper of index three; no presentation or torsion-freeness of H² is
assumed. A coefficient morphism doubling values is also tested through evaluation naturality.
-/

open CategoryTheory groupCohomology
noncomputable section
set_option autoImplicit false

namespace H2EvaluationTransferTests

private abbrev G := Multiplicative (ℤ × ℤ)
private abbrev A : Rep ℤ G := Rep.trivial ℤ G ℤ
private def e₁ : G := Multiplicative.ofAdd (1, 0)
private def e₂ : G := Multiplicative.ofAdd (0, 1)
private lemma commute_basis : Commute e₁ e₂ := ⟨mul_comm _ _⟩
private lemma action_one (g : G) (x : A) : A.ρ g x = x := rfl

private def cross : cocycles₂ A :=
  ⟨fun p => p.1.toAdd.1 * p.2.toAdd.2,
    (mem_cocycles₂_def _).mpr (fun g h i => by
      change h.toAdd.1 * i.toAdd.2 - (g.toAdd.1 + h.toAdd.1) * i.toAdd.2 +
        g.toAdd.1 * (h.toAdd.2 + i.toAdd.2) - g.toAdd.1 * h.toAdd.2 = 0
      ring)⟩

private abbrev eval := H2CommutingEvaluation A e₁ e₂ commute_basis
  (action_one e₁) (action_one e₂)
private abbrev crossClass : H2 A := H2π A cross

private lemma eval_class : eval crossClass = (1 : ℤ) := by
  rw [H2CommutingEvaluation_H2π]
  rfl

private def modThree : G →* Multiplicative (ZMod 3) :=
  AddMonoidHom.toMultiplicative
    ((Int.castAddHom (ZMod 3)).comp (AddMonoidHom.fst ℤ ℤ))
private abbrev H := modThree.ker
private lemma modThree_surjective : Function.Surjective modThree := by
  intro q
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (n := 3) q.toAdd
  refine ⟨Multiplicative.ofAdd (n, 0), ?_⟩
  exact congrArg Multiplicative.ofAdd hn

private lemma index_three : H.index = 3 := by
  rw [Subgroup.index_ker modThree]
  have hr : modThree.range = ⊤ := MonoidHom.range_eq_top.mpr modThree_surjective
  rw [hr]
  let e : (⊤ : Subgroup (Multiplicative (ZMod 3))) ≃ Multiplicative (ZMod 3) :=
    ⟨Subtype.val, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

private def τ : Cores.Transversal H := Classical.choice (Cores.Transversal.nonempty H)
private abbrev restricted : H2 (Rep.res H.subtype A) :=
  (map H.subtype (𝟙 (Rep.res H.subtype A)) 2).hom crossClass

private lemma transferred : Cores.cores A τ restricted = (3 : ℕ) • crossClass := by
  have h := congrArg (fun f : H2 A →ₗ[ℤ] H2 A => f crossClass)
    (Cores.cores_restriction_of_schreier A τ)
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, index_three]
    using h

example : H.index = 3 := index_three
example : eval crossClass = (1 : ℤ) := eval_class

example : crossClass ≠ 0 := by
  intro h
  have he := congrArg eval h
  rw [eval_class, map_zero] at he
  exact one_ne_zero he

example : eval (Cores.cores A τ restricted) = (3 : ℤ) := by
  rw [transferred, map_nsmul, eval_class]
  rfl

example : Cores.cores A τ restricted ≠ 0 := by
  intro h
  have he := congrArg eval h
  rw [transferred, map_nsmul, eval_class, map_zero] at he
  norm_num at he

private abbrev double : A ⟶ A := Rep.ofHom ⟨(2 : ℤ) • LinearMap.id, fun _ => rfl⟩

example : eval ((map (MonoidHom.id G) double 2).hom crossClass) = (2 : ℤ) := by
  rw [H2CommutingEvaluation_naturality double e₁ e₂ commute_basis
    (action_one e₁) (action_one e₂) (action_one e₁) (action_one e₂), eval_class]
  rfl

end H2EvaluationTransferTests
