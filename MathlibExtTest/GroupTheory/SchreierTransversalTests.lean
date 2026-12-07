/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SchreierTransversal
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.FinCases

/-!
# Right Schreier scans in a non-normal subgroup of S₃

The subgroup fixing the third point is `{1, (0 1)}`. The right transversal is
`{1, (0 2), (1 2)}`. A separate left transversal fails the right-transversal test. Concrete
representative and factor values pin down `t*g = factor*representative`; reversing the scan
changes its representative. The subgroup factor tuple and its ordered partial product are
checked, together with the top- and bottom-subgroup edge cases.
-/

open Subgroup Subgroup.RightTransversal
noncomputable section
set_option autoImplicit false

namespace SchreierTransversalTests

private abbrev G := Equiv.Perm (Fin 3)
private instance : Fintype G := fintypePerm (α := Fin 3)
private def s : G := Equiv.swap 0 1
private def u : G := Equiv.swap 0 2
private def v : G := Equiv.swap 1 2
private abbrev H : Subgroup G := MulAction.stabilizer G (2 : Fin 3)
private instance : DecidablePred (· ∈ H) := by
  intro g
  change Decidable (g (2 : Fin 3) = 2)
  infer_instance
private instance : Fintype H := Subtype.fintype (fun g : G => g ∈ H)
private abbrev rightSet : Set G := {1, u, v}
private abbrev leftSet : Set G := {1, u, v * s}
private def T : H.RightTransversal := ⟨rightSet, by
  change Function.Bijective (fun z : H × rightSet => (z.1 : G) * (z.2 : G))
  constructor
  · change ∀ a b : H × rightSet,
      (a.1 : G) * (a.2 : G) = (b.1 : G) * (b.2 : G) → a = b
    decide
  · change ∀ g : G, ∃ a : H × rightSet, (a.1 : G) * (a.2 : G) = g
    decide⟩
private def t0 : (T : Set G) := ⟨1, by
  change 1 ∈ rightSet
  decide⟩
private def tu : (T : Set G) := ⟨u, by
  change u ∈ rightSet
  decide⟩
private def tv : (T : Set G) := ⟨v, by
  change v ∈ rightSet
  decide⟩
private def hs : H := ⟨s, by decide⟩

private lemma eval_pair {K : Type} [Group K] {J : Subgroup K}
    (R : J.RightTransversal) (a : J) (b : (R : Set K)) :
    R.2.equiv ((a : K) * (b : K)) = (a, b) := by
  change R.2.equiv (R.2.equiv.symm (a, b)) = (a, b)
  exact R.2.equiv.apply_symm_apply (a, b)

private lemma rep_one_u : T.schreierRep t0 u = tu := by
  change (T.2.equiv (((1 : H) : G) * (tu : G))).2 = tu
  rw [eval_pair]

private lemma factor_one_u : T.schreierFactor t0 u = 1 := by
  change (T.2.equiv (((1 : H) : G) * (tu : G))).1 = 1
  rw [eval_pair]

private lemma rep_one_v : T.schreierRep t0 v = tv := by
  change (T.2.equiv (((1 : H) : G) * (tv : G))).2 = tv
  rw [eval_pair]

private lemma rep_u_v : T.schreierRep tu v = tu := by
  change (T.2.equiv ((tu : G) * v)).2 = tu
  have h : (tu : G) * v = (hs : G) * (tu : G) := by decide
  rw [h, eval_pair]

private lemma factor_u_v : T.schreierFactor tu v = hs := by
  change (T.2.equiv ((tu : G) * v)).1 = hs
  have h : (tu : G) * v = (hs : G) * (tu : G) := by decide
  rw [h, eval_pair]

private lemma rep_v_u : T.schreierRep tv u = tv := by
  change (T.2.equiv ((tv : G) * u)).2 = tv
  have h : (tv : G) * u = (hs : G) * (tv : G) := by decide
  rw [h, eval_pair]

private lemma rep_word : T.schreierRep t0 (u * v) = tu := by
  rw [T.schreierRep_mul, rep_one_u, rep_u_v]

private lemma factor_word : T.schreierFactor t0 (u * v) = hs := by
  rw [T.schreierFactor_mul, factor_one_u, rep_one_u, factor_u_v, one_mul]

private lemma factors : T.schreierFactorTuple t0 ![u, v] = ![(1 : H), hs] := by
  funext i
  fin_cases i
  · change T.schreierFactorTuple t0 ![u, v] 0 = 1
    exact (T.schreierFactorTuple_zero t0 ![u, v]).trans factor_one_u
  · change T.schreierFactorTuple t0 ![u, v] 1 = hs
    exact (T.schreierFactorTuple_one t0 ![u, v]).trans
      ((congrArg (fun t : (T : Set G) => T.schreierFactor t v) rep_one_u).trans factor_u_v)

example : Fintype.card H = 2 := by decide

example : H.index = 3 := by
  simp only [Subgroup.index_eq_card_div, Nat.card_eq_fintype_card]
  decide

example : ¬ H.Normal := by
  intro h
  have hc : u * s * u⁻¹ ∈ H := h.conj_mem s (by decide) u
  exact (by decide : u * s * u⁻¹ ∉ H) hc

example : IsComplement (H : Set G) rightSet := T.2
example : IsComplement leftSet (H : Set G) := by
  change Function.Bijective (fun z : leftSet × H => (z.1 : G) * (z.2 : G))
  constructor
  · change ∀ a b : leftSet × H,
      (a.1 : G) * (a.2 : G) = (b.1 : G) * (b.2 : G) → a = b
    decide
  · change ∀ g : G, ∃ a : leftSet × H, (a.1 : G) * (a.2 : G) = g
    decide
example : ¬ IsComplement (H : Set G) leftSet := by
  intro h
  change Function.Bijective (fun z : H × leftSet => (z.1 : G) * (z.2 : G)) at h
  let p : H × leftSet := (hs, ⟨u, by decide⟩)
  let q : H × leftSet := (1, ⟨v * s, by decide⟩)
  have hpq : (p.1 : G) * (p.2 : G) = (q.1 : G) * (q.2 : G) := by decide
  have he : p = q := h.1 hpq
  have hs1 := congrArg (fun z : H × leftSet => (z.1 : G)) he
  exact (by decide : s ≠ 1) hs1

example : (T.schreierRep t0 (u * v) : G) = u := congrArg Subtype.val rep_word
example : (T.schreierFactor t0 (u * v) : G) = s := congrArg Subtype.val factor_word

example : T.schreierRep t0 (u * v) = T.schreierRep (T.schreierRep t0 u) v :=
  T.schreierRep_mul t0 u v

example : T.schreierFactor t0 (u * v) =
    T.schreierFactor t0 u * T.schreierFactor (T.schreierRep t0 u) v :=
  T.schreierFactor_mul t0 u v

example : T.schreierRep t0 (u * v) ≠ T.schreierRep (T.schreierRep t0 v) u := by
  rw [rep_word, rep_one_v, rep_v_u]
  intro h
  exact (by decide : u ≠ v) (congrArg Subtype.val h)

example : T.schreierRepEquiv (u * v) t0 = tu := rep_word

example : (T.schreierRepEquiv (u * v)).symm tu = t0 := by
  apply (T.schreierRepEquiv (u * v)).symm_apply_eq.mpr
  exact rep_word.symm

example : T.schreierRepScan t0 ![u, v] 0 = t0 := T.schreierRepScan_get_zero t0 _

example : T.schreierRepScan t0 ![u, v] (2 : Fin 3) = tu := by
  change T.schreierRep t0 (Fin.partialProd ![u, v] (2 : Fin 3)) = tu
  have h : Fin.partialProd (![u, v] : Fin 2 → G) (2 : Fin 3) = u * v := by decide
  rw [h]
  exact rep_word

example : T.schreierFactorTuple t0 ![u, v] = ![(1 : H), hs] := factors

example : Fin.partialProd (T.schreierFactorTuple t0 ![u, v]) (2 : Fin 3) = hs := by
  rw [factors]
  decide

example : Fin.partialProd (T.schreierFactorTuple t0 ![u, v]) (2 : Fin 3) =
    (T.2.equiv ((t0 : G) * Fin.partialProd ![u, v] (2 : Fin 3))).1 :=
  T.factorTuple_partialProd t0 _ _

private abbrev C := Multiplicative (ZMod 2)
private def topT : (⊤ : Subgroup C).RightTransversal := ⟨{1}, by
  change IsComplement (Set.univ : Set C) {(1 : C)}
  exact Subgroup.isComplement_univ_singleton⟩
private def botT : (⊥ : Subgroup C).RightTransversal := ⟨Set.univ, by
  change IsComplement ({(1 : C)} : Set C) Set.univ
  exact Subgroup.isComplement_singleton_univ⟩
private def top0 : (topT : Set C) := ⟨1, by
  change (1 : C) ∈ ({1} : Set C)
  decide⟩
private def bot0 : (botT : Set C) := ⟨1, trivial⟩
private def c : C := Multiplicative.ofAdd (1 : ZMod 2)

example : (topT.schreierRep top0 c : C) = 1 := by
  change ((topT.2.equiv (((⟨c, trivial⟩ : (⊤ : Subgroup C)) : C) * (top0 : C))).2 : C) = 1
  rw [eval_pair]
  rfl

example : (topT.schreierFactor top0 c : C) = c := by
  change ((topT.2.equiv (((⟨c, trivial⟩ : (⊤ : Subgroup C)) : C) * (top0 : C))).1 : C) = c
  rw [eval_pair]

example : (botT.schreierFactor bot0 c : C) = 1 := by
  change ((botT.2.equiv (((1 : (⊥ : Subgroup C)) : C) *
    (⟨c, trivial⟩ : (botT : Set C)))).1 : C) = 1
  rw [eval_pair]
  rfl

end SchreierTransversalTests
