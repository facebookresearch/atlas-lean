/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.BucketElimination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.ZMod.Defs

/-!
# Tests for bucket elimination

* The path `0 - 1 - 2` with Boolean variables and the factor `neq i j`, equal to `1` when the
  values at `i` and `j` differ and `0` otherwise (`chain`): bucket elimination gives `2`, the
  number of proper 2-colourings, along the identity ordering and along the ordering that swaps
  `1` and `2`, and `0` over `ZMod 2`. Both scope bounds are attained along the identity
  ordering, and the scope of a message depends on the ordering.
* The same path with the factor `agree i j`, equal to `2` on agreement and `1` otherwise
  (`agreeChain`): the factors pending before the first variable give its marginal, `9`.
* Operation counts: `9` along the identity ordering and `15` along the swapped one; the timed
  entry for the bucket of `1` costs `3` and returns the message value; one variable with one
  factor on it and `100` factors with empty scope costs `101`, so the number of factors cannot
  be dropped from the bound.
* Controls: a factor that reads a variable outside its scope breaks correctness, and an empty
  bucket must still contribute its message.
-/

@[expose] public section

namespace Cslib.MachineLearning.BucketEliminationTests

open Cslib.MachineLearning.GraphicalModels.BucketElimination Finset

/-- Three Boolean variables. -/
abbrev B3 : Fin 3 → Type := fun _ => Bool

/-- The factor on `{i, j}` equal to `1` when the values at `i` and `j` differ and `0` otherwise,
with values in a commutative semiring. -/
def neq {R : Type*} [CommSemiring R] (i j : Fin 3) : Factor B3 R :=
  ⟨{i, j}, fun x => if x i = x j then 0 else 1⟩

/-- The path `0 - 1 - 2`: its full marginal counts the proper 2-colourings of the path. -/
def chain {R : Type*} [CommSemiring R] : List (Factor B3 R) := [neq 0 1, neq 1 2]

/-- The factor on `{i, j}` equal to `2` when the values at `i` and `j` agree and `1` otherwise. -/
def agree (i j : Fin 3) : Factor B3 ℕ :=
  ⟨{i, j}, fun x => if x i = x j then 2 else 1⟩

/-- The path `0 - 1 - 2` with agreement factors. -/
def agreeChain : List (Factor B3 ℕ) := [agree 0 1, agree 1 2]

private theorem be_t_neq_wellScoped {S : Type*} [CommSemiring S] (i j : Fin 3) :
    (neq i j : Factor B3 S).WellScoped := by
  unfold Factor.WellScoped neq
  intro x y h
  have hi : x i = y i := h i (by simp)
  have hj : x j = y j := h j (by simp)
  simp only [hi, hj]

private theorem be_t_agree_wellScoped (i j : Fin 3) : (agree i j).WellScoped := by
  unfold Factor.WellScoped agree
  intro x y h
  have hi : x i = y i := h i (by simp)
  have hj : x j = y j := h j (by simp)
  simp only [hi, hj]

/-- The factors of both chains are well scoped, over every commutative semiring for `chain`: the
hypothesis of `bucketElim_eq_fullMarginal` and `prod_pendingAt_eq_marginal` can be discharged. -/
theorem tW1_wellScoped :
    (∀ (R : Type) [CommSemiring R], ∀ f ∈ (chain : List (Factor B3 R)), f.WellScoped) ∧
      ∀ f ∈ agreeChain, f.WellScoped := by
  constructor
  · intro S _ f hf
    simp only [chain, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact be_t_neq_wellScoped 0 1
    · exact be_t_neq_wellScoped 1 2
  · intro f hf
    simp only [agreeChain, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact be_t_agree_wellScoped 0 1
    · exact be_t_agree_wellScoped 1 2

/-- Along the identity ordering, bucket elimination on `chain` gives `2` at every assignment, and
the full marginal, the number of proper 2-colourings of the path, is `2` (through
`bucketElim_eq_fullMarginal`). -/
theorem tE1_chain :
    (∀ x : ∀ v, B3 v, bucketElim (Equiv.refl (Fin 3)) (chain (R := ℕ)) x = 2) ∧
      fullMarginal (chain (R := ℕ)) = 2 := by
  have hfr : (List.finRange 3).reverse = [2, 1, 0] := by decide
  have s01 : (neq 0 1 : Factor B3 ℕ).scope = {0, 1} := rfl
  have s12 : (neq 1 2 : Factor B3 ℕ).scope = {1, 2} := rfl
  have h2no : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  have h2yes : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
  have hsc2 : (message 2 ([neq 1 2] : List (Factor B3 ℕ))).scope
      = {1} := by decide
  have h1y01 : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have h1y1 : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) := by decide
  have hm2 : ∀ x : ∀ v, B3 v,
      (message 2 ([neq 1 2] : List (Factor B3 ℕ))).fn x = 1 := by
    intro x
    unfold message neq
    simp only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [Fintype.sum_bool]
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [Function.update_of_ne h12, Function.update_self]
    cases (x 1) <;> simp
  have hsc1 : (message 1 ([neq 0 1,
      message 2 ([neq 1 2] : List (Factor B3 ℕ))] : List (Factor B3 ℕ))).scope
      = {0} := by decide
  have h0y0 : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)) := by decide
  have hm1 : ∀ x : ∀ v, B3 v, (message 1 ([neq 0 1,
      message 2 ([neq 1 2] : List (Factor B3 ℕ))] : List (Factor B3 ℕ))).fn
      x = 1 := by
    intro x
    have houter : (message 1 ([neq 0 1,
        message 2 ([neq 1 2] : List (Factor B3 ℕ))] : List (Factor B3 ℕ))).fn
        x = ∑ a : B3 1, ([neq 0 1,
        message 2 ([neq 1 2] : List (Factor B3 ℕ))].map fun f =>
          f.fn (Function.update x 1 a)).prod := rfl
    rw [houter]
    simp only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [Fintype.sum_bool]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hm2u : ∀ a : B3 1, (message 2
        ([neq 1 2] : List (Factor B3 ℕ))).fn (Function.update x 1 a)
        = 1 := fun a => hm2 _
    have hneq : ∀ y : ∀ v, B3 v,
        (neq 0 1 : Factor B3 ℕ).fn y = if y 0 = y 1 then 0 else 1 :=
      fun y => rfl
    simp only [hm2u, mul_one, hneq, Function.update_of_ne h01,
      Function.update_self]
    cases (x 0) <;> simp
  have hm0 : ∀ x : ∀ v, B3 v, (message 0 ([message 1 ([neq 0 1,
      message 2 ([neq 1 2] : List (Factor B3 ℕ))] : List (Factor B3 ℕ))]
      : List (Factor B3 ℕ))).fn x = 2 := by
    intro x
    have houter : (message 0 ([message 1 ([neq 0 1,
        message 2 ([neq 1 2] : List (Factor B3 ℕ))] : List (Factor B3 ℕ))]
        : List (Factor B3 ℕ))).fn x = ∑ a : B3 0,
        ([message 1 ([neq 0 1,
        message 2 ([neq 1 2] : List (Factor B3 ℕ))] : List (Factor B3 ℕ))].map
          fun f => f.fn (Function.update x 0 a)).prod := rfl
    rw [houter]
    simp only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [Fintype.sum_bool]
    have hm1u : ∀ a : B3 0, (message 1 ([neq 0 1,
        message 2 ([neq 1 2] : List (Factor B3 ℕ))] : List (Factor B3 ℕ))).fn
        (Function.update x 0 a) = 1 := fun a => hm1 _
    simp [hm1u]
  have hrun : ∀ x : ∀ v, B3 v,
      bucketElim (Equiv.refl (Fin 3)) (chain (R := ℕ)) x = 2 := by
    intro x
    unfold bucketElim
    rw [hfr]
    simp [eliminate, chain, s01, s12, h2no, h2yes, hsc2, h1y01,
      h1y1, hsc1, h0y0, hm0]
  have hF : ∀ f ∈ (chain (R := ℕ)), f.WellScoped :=
    tW1_wellScoped.1 ℕ
  have hEq := bucketElim_eq_fullMarginal (Equiv.refl (Fin 3)) hF
    (fun _ => false)
  rw [hrun] at hEq
  exact ⟨hrun, hEq.symm⟩

/-- Along the ordering that swaps `1` and `2`, which eliminates `1` first, bucket elimination on
`chain` still gives `2`. -/
theorem tE2_chain_swap :
    ∀ x : ∀ v, B3 v, bucketElim (Equiv.swap (1 : Fin 3) 2) (chain (R := ℕ)) x = 2 := by
  have hF : ∀ f ∈ (chain (R := ℕ)), f.WellScoped :=
    tW1_wellScoped.1 ℕ
  intro x
  have hEq := bucketElim_eq_fullMarginal (Equiv.swap (1 : Fin 3) 2) hF x
  rw [hEq]
  exact tE1_chain.2

/-- Over `ZMod 2`, where `2 = 0`, bucket elimination on `chain` gives `0` at every assignment and
the full marginal is `0` (through `bucketElim_eq_fullMarginal`). -/
theorem tE3_chain_zmod2 :
    (∀ x : ∀ v, B3 v, bucketElim (Equiv.refl (Fin 3)) (chain (R := ZMod 2)) x = 0) ∧
      fullMarginal (chain (R := ZMod 2)) = 0 := by
  have hfr : (List.finRange 3).reverse = [2, 1, 0] := by decide
  have s01 : (neq 0 1 : Factor B3 (ZMod 2)).scope = {0, 1} := rfl
  have s12 : (neq 1 2 : Factor B3 (ZMod 2)).scope = {1, 2} := rfl
  have h2no : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  have h2yes : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
  have hsc2 : (message 2 ([neq 1 2] : List (Factor B3 (ZMod 2)))).scope
      = {1} := by decide
  have h1y01 : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have h1y1 : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) := by decide
  have hm2 : ∀ x : ∀ v, B3 v,
      (message 2 ([neq 1 2] : List (Factor B3 (ZMod 2)))).fn x = 1 := by
    intro x
    unfold message neq
    simp only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [Fintype.sum_bool]
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [Function.update_of_ne h12, Function.update_self]
    cases (x 1) <;> simp
  have hsc1 : (message 1 ([neq 0 1,
      message 2 ([neq 1 2] : List (Factor B3 (ZMod 2)))]
      : List (Factor B3 (ZMod 2)))).scope = {0} := by decide
  have h0y0 : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)) := by decide
  have hm1 : ∀ x : ∀ v, B3 v, (message 1 ([neq 0 1,
      message 2 ([neq 1 2] : List (Factor B3 (ZMod 2)))]
      : List (Factor B3 (ZMod 2)))).fn x = 1 := by
    intro x
    have houter : (message 1 ([neq 0 1,
        message 2 ([neq 1 2] : List (Factor B3 (ZMod 2)))]
        : List (Factor B3 (ZMod 2)))).fn x = ∑ a : B3 1, ([neq 0 1,
        message 2 ([neq 1 2] : List (Factor B3 (ZMod 2)))].map fun f =>
          f.fn (Function.update x 1 a)).prod := rfl
    rw [houter]
    simp only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [Fintype.sum_bool]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hm2u : ∀ a : B3 1, (message 2
        ([neq 1 2] : List (Factor B3 (ZMod 2)))).fn
        (Function.update x 1 a) = 1 := fun a => hm2 _
    have hneq : ∀ y : ∀ v, B3 v,
        (neq 0 1 : Factor B3 (ZMod 2)).fn y =
          if y 0 = y 1 then 0 else 1 := fun y => rfl
    simp only [hm2u, mul_one, hneq, Function.update_of_ne h01,
      Function.update_self]
    cases (x 0) <;> simp
  have hm0 : ∀ x : ∀ v, B3 v, (message 0 ([message 1 ([neq 0 1,
      message 2 ([neq 1 2] : List (Factor B3 (ZMod 2)))]
      : List (Factor B3 (ZMod 2)))] : List (Factor B3 (ZMod 2)))).fn
      x = 0 := by
    intro x
    have houter : (message 0 ([message 1 ([neq 0 1,
        message 2 ([neq 1 2] : List (Factor B3 (ZMod 2)))]
        : List (Factor B3 (ZMod 2)))] : List (Factor B3 (ZMod 2)))).fn
        x = ∑ a : B3 0, ([message 1 ([neq 0 1,
        message 2 ([neq 1 2] : List (Factor B3 (ZMod 2)))]
        : List (Factor B3 (ZMod 2)))].map fun f =>
          f.fn (Function.update x 0 a)).prod := rfl
    rw [houter]
    simp only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [Fintype.sum_bool]
    have hm1u : ∀ a : B3 0, (message 1 ([neq 0 1,
        message 2 ([neq 1 2] : List (Factor B3 (ZMod 2)))]
        : List (Factor B3 (ZMod 2)))).fn (Function.update x 0 a) = 1 :=
      fun a => hm1 _
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [hm1u, h11]
  have hrun : ∀ x : ∀ v, B3 v,
      bucketElim (Equiv.refl (Fin 3)) (chain (R := ZMod 2)) x = 0 := by
    intro x
    unfold bucketElim
    rw [hfr]
    simp [eliminate, chain, s01, s12, h2no, h2yes, hsc2, h1y01,
      h1y1, hsc1, h0y0, hm0]
  have hF : ∀ f ∈ (chain (R := ZMod 2)), f.WellScoped :=
    tW1_wellScoped.1 (ZMod 2)
  have hEq := bucketElim_eq_fullMarginal (Equiv.refl (Fin 3)) hF
    (fun _ => false)
  rw [hrun] at hEq
  exact ⟨hrun, hEq.symm⟩

/-- Along the identity ordering, which ranks `0` first, the product of the factors of
`agreeChain` pending before `0` is eliminated is `9` at every assignment, and so is the marginal
of `0` at its value (through `prod_pendingAt_eq_marginal`). -/
theorem tE4_single_variable_marginal :
    ∀ x : ∀ v, B3 v,
      ((pendingAt (Equiv.refl (Fin 3)) agreeChain 0).map fun f => f.fn x).prod = 9 ∧
        ∑ y ∈ univ.filter (fun y : ∀ w, B3 w => y 0 = x 0),
          (agreeChain.map fun f => f.fn y).prod = 9 := by
  have hfr : (List.finRange 3).reverse = [2, 1, 0] := by decide
  have hfilt : (([2, 1, 0] : List (Fin 3)).filter
      fun i => (Equiv.refl (Fin 3)) 0 < i) = [2, 1] := by decide
  have s01 : (agree 0 1).scope = {0, 1} := rfl
  have s12 : (agree 1 2).scope = {1, 2} := rfl
  have h2no : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  have h2yes : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
  have hsc2 : (message 2 ([agree 1 2] : List (Factor B3 ℕ))).scope
      = {1} := by decide
  have h1y01 : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have h1y1 : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) := by decide
  have hm2 : ∀ x : ∀ v, B3 v,
      (message 2 ([agree 1 2] : List (Factor B3 ℕ))).fn x = 3 := by
    intro x
    unfold message agree
    simp only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [Fintype.sum_bool]
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [Function.update_of_ne h12, Function.update_self]
    cases (x 1) <;> simp
  have hm1 : ∀ x : ∀ v, B3 v, (message 1 ([agree 0 1,
      message 2 ([agree 1 2] : List (Factor B3 ℕ))] : List (Factor B3 ℕ))).fn
      x = 9 := by
    intro x
    have houter : (message 1 ([agree 0 1,
        message 2 ([agree 1 2] : List (Factor B3 ℕ))] : List (Factor B3 ℕ))).fn
        x = ∑ a : B3 1, ([agree 0 1,
        message 2 ([agree 1 2] : List (Factor B3 ℕ))].map fun f =>
          f.fn (Function.update x 1 a)).prod := rfl
    rw [houter]
    simp only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [Fintype.sum_bool]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hm2u : ∀ a : B3 1, (message 2
        ([agree 1 2] : List (Factor B3 ℕ))).fn (Function.update x 1 a)
        = 3 := fun a => hm2 _
    have hagree : ∀ y : ∀ v, B3 v,
        (agree 0 1 : Factor B3 ℕ).fn y = if y 0 = y 1 then 2 else 1 :=
      fun y => rfl
    simp only [hm2u, hagree, Function.update_of_ne h01,
      Function.update_self]
    cases (x 0) <;> simp
  have helim2 : eliminate 2 agreeChain
      = [agree 0 1, message 2 [agree 1 2]] := by
    unfold eliminate agreeChain
    simp [List.filter_nil, s01, s12, h2no, h2yes]
  have helim1 : eliminate 1 [agree 0 1, message 2 [agree 1 2]]
      = [message 1 [agree 0 1, message 2 [agree 1 2]]] := by
    unfold eliminate
    simp [List.filter_nil, s01, hsc2, h1y01, h1y1]
  have hpend : pendingAt (Equiv.refl (Fin 3)) agreeChain 0
      = [message 1 [agree 0 1, message 2 [agree 1 2]]] := by
    have e2 : (Equiv.refl (Fin 3)).symm 2 = 2 := rfl
    have e1 : (Equiv.refl (Fin 3)).symm 1 = 1 := rfl
    unfold pendingAt
    rw [hfr, hfilt]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [e2, e1, helim2, helim1]
  intro x
  have hprod : ((pendingAt (Equiv.refl (Fin 3)) agreeChain 0).map
      fun f => f.fn x).prod = 9 := by
    rw [hpend]
    simp only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hm1]
  have hF : ∀ f ∈ agreeChain, f.WellScoped := tW1_wellScoped.2
  have hEq := prod_pendingAt_eq_marginal (Equiv.refl (Fin 3)) hF
    (fun _ => Fin.zero_le _) x
  exact ⟨hprod, hEq.symm.trans hprod⟩

/-- Along the identity ordering the primal graph of `chain` is the path, of induced width `1`;
the message of the bucket of `2` has scope `{1}`, of size `1`, and with `2` it has `{1, 2}`, of
size `2`: both scope bounds (`card_message_scope_le`, `card_insert_message_scope_le`) are
attained. -/
theorem tS1_scope_bounds_tight :
    primalGraph (chain (R := ℕ)) = SimpleGraph.pathGraph 3 ∧
      SimpleGraph.inducedWidth (Equiv.refl (Fin 3)) (primalGraph (chain (R := ℕ))) = 1 ∧
      (message 2 (bucket (Equiv.refl (Fin 3)) (chain (R := ℕ)) 2)).scope = {1} ∧
      insert 2 (message 2 (bucket (Equiv.refl (Fin 3)) (chain (R := ℕ)) 2)).scope = {1, 2} := by
  have hfr : (List.finRange 3).reverse = [2, 1, 0] := by decide
  have hfilt : (([2, 1, 0] : List (Fin 3)).filter fun i => (Equiv.refl (Fin 3)) 2 < i)
      = [] := by decide
  have hpend : pendingAt (Equiv.refl (Fin 3)) (chain (R := ℕ)) 2
      = (chain (R := ℕ)) := by
    unfold pendingAt
    rw [hfr, hfilt, List.foldl_nil]
  have s01 : (neq 0 1 : Factor B3 ℕ).scope = {0, 1} := rfl
  have s12 : (neq 1 2 : Factor B3 ℕ).scope = {1, 2} := rfl
  have h2no : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  have h2yes : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
  have hbuck : bucket (Equiv.refl (Fin 3)) (chain (R := ℕ)) 2 = [neq 1 2] := by
    unfold bucket
    rw [hpend]
    simp [chain, List.filter_nil, s01, s12, h2no, h2yes]
  have hsc2 : (message 2 ([neq 1 2] : List (Factor B3 ℕ))).scope = {1} := by
    decide
  have hG : primalGraph (chain (R := ℕ)) = SimpleGraph.pathGraph 3 := by
    apply SimpleGraph.ext
    funext x y
    fin_cases x <;> fin_cases y <;> apply propext <;>
      simp only [primalGraph, SimpleGraph.pathGraph_adj] <;> decide
  have hW : SimpleGraph.inducedWidth (Equiv.refl (Fin 3))
      (primalGraph (chain (R := ℕ))) = 1 := by
    rw [hG]
    exact SimpleGraph.inducedWidth_pathGraph (by decide)
  have hsc : (message 2 (bucket (Equiv.refl (Fin 3)) (chain (R := ℕ)) 2)).scope
      = {1} := by
    rw [hbuck]
    exact hsc2
  have hins : insert 2
      (message 2 (bucket (Equiv.refl (Fin 3)) (chain (R := ℕ)) 2)).scope
      = {1, 2} := by
    rw [hbuck, hsc2]
    decide
  exact ⟨hG, hW, hsc, hins⟩

/-- Along the ordering that swaps `1` and `2`, the message of the bucket of `1` has scope
`{0, 2}`, larger than the induced width `1` of the identity ordering: the scope bound must use
the induced width of the ordering that is run. -/
theorem tS2_scope_depends_order :
    (message 1 (bucket (Equiv.swap (1 : Fin 3) 2) (chain (R := ℕ)) 1)).scope = {0, 2} ∧
      SimpleGraph.inducedWidth (Equiv.refl (Fin 3)) (primalGraph (chain (R := ℕ))) <
        (message 1 (bucket (Equiv.swap (1 : Fin 3) 2) (chain (R := ℕ)) 1)).scope.card := by
  have hfr : (List.finRange 3).reverse = [2, 1, 0] := by decide
  have hfilt : (([2, 1, 0] : List (Fin 3)).filter fun i => (Equiv.swap (1 : Fin 3) 2) 1 < i)
      = [] := by decide
  have hpend : pendingAt (Equiv.swap (1 : Fin 3) 2) (chain (R := ℕ)) 1
      = (chain (R := ℕ)) := by
    unfold pendingAt
    rw [hfr, hfilt, List.foldl_nil]
  have s01 : (neq 0 1 : Factor B3 ℕ).scope = {0, 1} := rfl
  have s12 : (neq 1 2 : Factor B3 ℕ).scope = {1, 2} := rfl
  have h1y01 : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have h1y12 : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
  have hbuck : bucket (Equiv.swap (1 : Fin 3) 2) (chain (R := ℕ)) 1
      = [neq 0 1, neq 1 2] := by
    unfold bucket
    rw [hpend]
    simp [chain, List.filter_nil, s01, s12, h1y01, h1y12]
  have hsc : (message 1 ([neq 0 1, neq 1 2] : List (Factor B3 ℕ))).scope
      = {0, 2} := by decide
  have hW := tS1_scope_bounds_tight.2.1
  have hmain : (message 1 (bucket (Equiv.swap (1 : Fin 3) 2) (chain (R := ℕ)) 1)).scope
      = {0, 2} := by
    rw [hbuck]
    exact hsc
  have hcard : (message 1 (bucket (Equiv.swap (1 : Fin 3) 2) (chain (R := ℕ)) 1)).scope.card
      = 2 := by
    rw [hmain]
    decide
  rw [hW]
  exact ⟨hmain, by rw [hcard]; decide⟩

/-- The operation count of timed bucket elimination on `chain` is `2 + 6 + 1 + 0 = 9` along the
identity ordering and `12 + 2 + 1 + 0 = 15` along the ordering that swaps `1` and `2`
(through `bucketElimM_time`). -/
theorem tC1_time_orders :
    ∀ x : ∀ v, B3 v,
      (bucketElimM (Equiv.refl (Fin 3)) (chain (R := ℕ)) x).time = 9 ∧
        (bucketElimM (Equiv.swap (1 : Fin 3) 2) (chain (R := ℕ)) x).time = 15 := by
  intro x
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hn0 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hn1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h9 : (bucketElimM (Equiv.refl (Fin 3)) (chain (R := ℕ)) x).time = 9 := by
    rw [bucketElimM_time]
    rw [huniv, Finset.sum_insert hn0, Finset.sum_insert hn1,
      Finset.sum_singleton]
    have e0 : stepCost 0 (pendingAt (Equiv.refl (Fin 3)) (chain (R := ℕ)) 0)
        = 1 := by decide
    have e1 : stepCost 1 (pendingAt (Equiv.refl (Fin 3)) (chain (R := ℕ)) 1)
        = 6 := by decide
    have e2 : stepCost 2 (pendingAt (Equiv.refl (Fin 3)) (chain (R := ℕ)) 2)
        = 2 := by decide
    rw [e0, e1, e2]
    decide
  have h15 : (bucketElimM (Equiv.swap (1 : Fin 3) 2) (chain (R := ℕ)) x).time
      = 15 := by
    rw [bucketElimM_time]
    rw [huniv, Finset.sum_insert hn0, Finset.sum_insert hn1,
      Finset.sum_singleton]
    have e0 : stepCost 0 (pendingAt (Equiv.swap (1 : Fin 3) 2) (chain (R := ℕ)) 0)
        = 1 := by decide
    have e1 : stepCost 1 (pendingAt (Equiv.swap (1 : Fin 3) 2) (chain (R := ℕ)) 1)
        = 12 := by decide
    have e2 : stepCost 2 (pendingAt (Equiv.swap (1 : Fin 3) 2) (chain (R := ℕ)) 2)
        = 2 := by decide
    rw [e0, e1, e2]
    decide
  exact ⟨h9, h15⟩

/-- The bound of `bucketElimM_time_le` for `chain` along the identity ordering, with `k = 2`:
`9 ≤ (2 + 6) * 2 ^ 2 + 5`. -/
theorem tC2_bound_instance :
    ∀ x : ∀ v, B3 v,
      (bucketElimM (Equiv.refl (Fin 3)) (chain (R := ℕ)) x).time ≤
        ((chain (R := ℕ)).length + 2 * 3) *
            2 ^ (SimpleGraph.inducedWidth (Equiv.refl (Fin 3)) (primalGraph (chain (R := ℕ))) + 1) +
          ((chain (R := ℕ)).length + 3) := by
  intro x
  have hk : ∀ v : Fin 3, Fintype.card (B3 v) ≤ 2 := by decide
  exact bucketElimM_time_le (Equiv.refl (Fin 3)) (chain (R := ℕ)) x hk

/-- The timed entry for the bucket of `1` along the identity ordering, two factors and a
variable with two values, costs `entryCost 2 2 = 3` (through `entryM_time`) and returns the
value `1` of the message (through `entryM_ret`). -/
theorem tC3_entry_certificate :
    ∀ x : ∀ v, B3 v,
      (entryM 1 (bucket (Equiv.refl (Fin 3)) (chain (R := ℕ)) 1) x
          (univ : Finset (B3 1)).toList).time = 3 ∧
        (entryM 1 (bucket (Equiv.refl (Fin 3)) (chain (R := ℕ)) 1) x
          (univ : Finset (B3 1)).toList).ret = 1 := by
  intro x
  rw [entryM_time, entryM_ret]
  have hfr : (List.finRange 3).reverse = [2, 1, 0] := by decide
  have hfilt : (([2, 1, 0] : List (Fin 3)).filter fun i => (Equiv.refl (Fin 3)) 1 < i)
      = [2] := by decide
  have hpend : pendingAt (Equiv.refl (Fin 3)) (chain (R := ℕ)) 1
      = eliminate 2 (chain (R := ℕ)) := by
    unfold pendingAt
    rw [hfr, hfilt]
    simp only [List.foldl_cons, List.foldl_nil, Equiv.refl_symm,
      Equiv.refl_apply]
  have s01 : (neq 0 1 : Factor B3 ℕ).scope = {0, 1} := rfl
  have s12 : (neq 1 2 : Factor B3 ℕ).scope = {1, 2} := rfl
  have h2no : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  have h2yes : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
  have hsc2 : (message 2 ([neq 1 2] : List (Factor B3 ℕ))).scope
      = {1} := by decide
  have h1y01 : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have h1y1 : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) := by decide
  have hbuck : bucket (Equiv.refl (Fin 3)) (chain (R := ℕ)) 1
      = [neq 0 1, message 2 ([neq 1 2] : List (Factor B3 ℕ))] := by
    unfold bucket
    rw [hpend]
    simp [eliminate, chain, List.filter_nil, s01, s12, h2no, h2yes, hsc2,
      h1y01, h1y1]
  have hm2 : ∀ x : ∀ v, B3 v,
      (message 2 ([neq 1 2] : List (Factor B3 ℕ))).fn x = 1 := by
    intro x
    unfold message neq
    simp only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [Fintype.sum_bool]
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [Function.update_of_ne h12, Function.update_self]
    cases (x 1) <;> simp
  have hm1 : ∀ x : ∀ v, B3 v, (message 1 ([neq 0 1,
      message 2 ([neq 1 2] : List (Factor B3 ℕ))] : List (Factor B3 ℕ))).fn
      x = 1 := by
    intro x
    have houter : (message 1 ([neq 0 1,
        message 2 ([neq 1 2] : List (Factor B3 ℕ))] : List (Factor B3 ℕ))).fn
        x = ∑ a : B3 1, ([neq 0 1,
        message 2 ([neq 1 2] : List (Factor B3 ℕ))].map fun f =>
          f.fn (Function.update x 1 a)).prod := rfl
    rw [houter]
    simp only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [Fintype.sum_bool]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hm2u : ∀ a : B3 1, (message 2
        ([neq 1 2] : List (Factor B3 ℕ))).fn (Function.update x 1 a)
        = 1 := fun a => hm2 _
    have hneq : ∀ y : ∀ v, B3 v,
        (neq 0 1 : Factor B3 ℕ).fn y = if y 0 = y 1 then 0 else 1 :=
      fun y => rfl
    simp only [hm2u, mul_one, hneq, Function.update_of_ne h01,
      Function.update_self]
    cases (x 0) <;> simp
  rw [hbuck]
  have hcard : Fintype.card (B3 1) = 2 := by decide
  rw [hcard]
  exact ⟨rfl, hm1 x⟩

/-- One Boolean variable, one factor on it and `100` factors with empty scope: the operation
count is `1 + 100 = 101`, the induced width is `0`, and the bound of `bucketElimM_time_le`
without its number of factors, `2 * 1 * 2 ^ (0 + 1) + 1 = 5`, is smaller than the count. -/
theorem tC4_length_term_needed :
    let F : List (Factor (fun _ : Fin 1 => Bool) ℕ) :=
      ⟨{0}, fun _ => 1⟩ :: List.replicate 100 ⟨∅, fun _ => 1⟩
    (∀ x, (bucketElimM (Equiv.refl (Fin 1)) F x).time = 101) ∧
      SimpleGraph.inducedWidth (Equiv.refl (Fin 1)) (primalGraph F) = 0 ∧
      2 * 1 * 2 ^ (SimpleGraph.inducedWidth (Equiv.refl (Fin 1)) (primalGraph F) + 1) + 1 <
        101 := by
  intro F
  have hfin1 : ∀ a b : Fin 1, a = b := by decide
  have hGH : ∀ G H : SimpleGraph (Fin 1), G = H := by
    intro G H
    apply SimpleGraph.ext
    funext a b
    rw [hfin1 a b]
    have h1 : ¬ G.Adj b b := SimpleGraph.irrefl G
    have h2 : ¬ H.Adj b b := SimpleGraph.irrefl H
    simp only [h1, h2]
  have hG : primalGraph F = SimpleGraph.pathGraph 1 := hGH _ _
  have hW : SimpleGraph.inducedWidth (Equiv.refl (Fin 1)) (primalGraph F)
      = 0 := by
    rw [hG]
    exact SimpleGraph.inducedWidth_pathGraph_of_le_one (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [bucketElimM_time]
    have hfr1 : (List.finRange 1).reverse = [0] := by decide
    have hfilt1 : (([0] : List (Fin 1)).filter fun i =>
        (Equiv.refl (Fin 1)) 0 < i) = [] := by decide
    have hpend0 : pendingAt (Equiv.refl (Fin 1)) F 0 = F := by
      unfold pendingAt
      rw [hfr1, hfilt1, List.foldl_nil]
    have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [huniv1, Finset.sum_singleton, hpend0]
    have ha0 : (0 : Fin 1) ∈ ({0} : Finset (Fin 1)) := by decide
    have hb0 : (0 : Fin 1) ∉ (∅ : Finset (Fin 1)) := by decide
    have hbuckF : (F.filter fun f => (0 : Fin 1) ∈ f.scope)
        = [⟨{0}, fun _ => 1⟩] := by
      simp only [F]
      simp [ha0, hb0]
    have hnotF : (F.filter fun f => (0 : Fin 1) ∉ f.scope)
        = List.replicate 100 ⟨∅, fun _ => 1⟩ := by
      simp only [F]
      simp [ha0, hb0]
    have hscope0 : (message (0 : Fin 1)
        ([⟨{0}, fun _ => 1⟩] : List (Factor (fun _ : Fin 1 => Bool) ℕ))).scope
        = ∅ := by decide
    have hcard0 : Fintype.card Bool = 2 := Fintype.card_bool
    have hstep : stepCost (0 : Fin 1) F = 1 := by
      simp [stepCost, entryCost, hbuckF, hscope0, hcard0, List.length_cons,
        List.length_nil]
    have hfold : (([0] : List (Fin 1)).foldl
        (fun P i => eliminate ((Equiv.refl (Fin 1)).symm i) P) F)
        = eliminate (0 : Fin 1) F := by
      simp only [List.foldl_cons, List.foldl_nil, Equiv.refl_symm,
        Equiv.refl_apply]
    have helim : eliminate (0 : Fin 1) F
        = List.replicate 100 (⟨∅, fun _ => 1⟩ :
          Factor (fun _ : Fin 1 => Bool) ℕ)
          ++ [message (0 : Fin 1)
            ([⟨{0}, fun _ => 1⟩] : List (Factor (fun _ : Fin 1 => Bool) ℕ))] := by
      unfold eliminate
      rw [hnotF, hbuckF]
    rw [hstep, hfr1, hfold, helim, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
  · exact hW
  · rw [hW]
    decide

/-- A factor on `{0}` whose value reads the variable `1` is not well scoped, and for it bucket
elimination gives `0` at the all-`false` assignment while the full marginal is `2`: the
well-scoped hypothesis of `bucketElim_eq_fullMarginal` cannot be dropped. -/
theorem bucketElim_needs_wellScoped :
    let bad : Factor (fun _ : Fin 2 => Bool) ℕ := ⟨{0}, fun x => if x 1 then 1 else 0⟩
    ¬ bad.WellScoped ∧ bucketElim (Equiv.refl (Fin 2)) [bad] (fun _ => false) = 0 ∧
      fullMarginal [bad] = 2 := by
  intro bad
  refine ⟨?_, ?_, ?_⟩
  · intro hws
    have hbad : bad = (⟨{0}, fun x => if x 1 then (1:ℕ) else 0⟩ :
        Factor (fun _ : Fin 2 => Bool) ℕ) := rfl
    rw [hbad] at hws
    unfold Factor.WellScoped at hws
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hagree : ∀ i ∈ ↑({0} : Finset (Fin 2)),
        (fun _ => false) i = Function.update (fun _ => false) (1 : Fin 2) true i := by
      intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      rw [Function.update_of_ne h01]
    have hcon := hws hagree
    simp at hcon
  · have hfr : (List.finRange 2).reverse = [1, 0] := by decide
    have sbad : bad.scope = {0} := rfl
    have h1no : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    have h0yes : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
    have hsc1 : (message 1 ([] : List (Factor (fun _ : Fin 2 => Bool) ℕ))).scope = ∅ := by
      decide
    have h0no : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
    have hm1 : ∀ x, (message 1 ([] : List (Factor (fun _ : Fin 2 => Bool) ℕ))).fn x = 2 := by
      intro x
      unfold message
      simp only [List.map_nil, List.prod_nil]
      decide
    have hm0 : (message 0 [bad]).fn (fun _ => false) = 0 := by
      unfold message
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [Fintype.sum_bool]
      have hbadfn : ∀ y, bad.fn y = (if y 1 then (1:ℕ) else 0) := fun y => rfl
      simp [hbadfn]
    have hrun : bucketElim (Equiv.refl (Fin 2)) [bad] (fun _ => false) = 0 := by
      unfold bucketElim
      rw [hfr]
      simp [eliminate, sbad, h1no, hsc1, h0no, h0yes, hm1, hm0]
    exact hrun
  · let good : Factor (fun _ : Fin 2 => Bool) ℕ :=
      ⟨{1}, fun x => if x 1 then 1 else 0⟩
    have sgood : good.scope = {1} := rfl
    have h1yes1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
    have hgood : good.WellScoped := by
      unfold Factor.WellScoped
      intro x y h
      have h1 : x 1 = y 1 := h 1 (by simp [sgood])
      change (if x 1 then (1:ℕ) else 0) = (if y 1 then 1 else 0)
      rw [h1]
    have hF : ∀ f ∈ [good], f.WellScoped := by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      exact hgood
    have hsc1g : (message 1 [good]).scope = ∅ := by decide
    have h0noE : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
    have hm1g : ∀ x, (message 1 [good]).fn x = 1 := by
      intro x
      unfold message
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [Fintype.sum_bool]
      have hgoodfn : ∀ y, good.fn y = (if y 1 then (1:ℕ) else 0) := fun y => rfl
      simp [hgoodfn, Function.update_self]
    have hm0e : ∀ x, (message 0 ([] : List (Factor (fun _ : Fin 2 => Bool) ℕ))).fn x = 2 := by
      intro x
      unfold message
      simp only [List.map_nil, List.prod_nil]
      decide
    have hfr : (List.finRange 2).reverse = [1, 0] := by decide
    have hrunG : bucketElim (Equiv.refl (Fin 2)) [good] (fun _ => false) = 2 := by
      unfold bucketElim
      rw [hfr]
      simp [eliminate, sgood, h1yes1, hsc1g, h0noE, hm1g, hm0e]
    have hEq := bucketElim_eq_fullMarginal (Equiv.refl (Fin 2)) hF (fun _ => false)
    rw [hrunG] at hEq
    have hsame : fullMarginal [bad] = fullMarginal [good] := rfl
    rw [hsame]
    exact hEq.symm

/-- With one Boolean variable and no factors, bucket elimination gives `2`, the full marginal:
the empty bucket contributes its message, the constant `2`, and skipping it would give `1`. -/
theorem bucketElim_empty_bucket :
    (∀ x, bucketElim (Equiv.refl (Fin 1)) ([] : List (Factor (fun _ : Fin 1 => Bool) ℕ)) x = 2) ∧
      fullMarginal ([] : List (Factor (fun _ : Fin 1 => Bool) ℕ)) = 2 := by
  have hfr : (List.finRange 1).reverse = [0] := by decide
  have e0 : (Equiv.refl (Fin 1)).symm (0 : Fin 1) = 0 := by decide
  have hrun : ∀ x, bucketElim (Equiv.refl (Fin 1))
      ([] : List (Factor (fun _ : Fin 1 => Bool) ℕ)) x = 2 := by
    intro x
    unfold bucketElim
    rw [hfr]
    simp only [List.foldl_cons, List.foldl_nil, e0, eliminate, List.filter_nil,
      List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hm : (message 0
        ([] : List (Factor (fun _ : Fin 1 => Bool) ℕ))).fn x = 2 := by
      unfold message
      simp only [List.map_nil, List.prod_nil]
      decide
    simp only [hm, mul_one]
  have hF : ∀ f ∈ ([] : List (Factor (fun _ : Fin 1 => Bool) ℕ)), f.WellScoped := by
    intro f hf
    simp at hf
  have hEq := bucketElim_eq_fullMarginal (Equiv.refl (Fin 1)) hF (fun _ => false)
  rw [hrun] at hEq
  exact ⟨hrun, hEq.symm⟩

#print axioms wellScoped_message
#print axioms bucketElim_eq_fullMarginal
#print axioms prod_pendingAt_eq_marginal
#print axioms order_le_of_mem_scope_of_mem_pendingAt
#print axioms eq_or_lt_and_adj_of_mem_scope_of_mem_bucket
#print axioms card_insert_message_scope_le
#print axioms card_message_scope_le
#print axioms bucketElimM_ret
#print axioms bucketElimM_time
#print axioms bucketElimM_time_le
#print axioms tableEntries_le
#print axioms entryM_ret
#print axioms entryM_time

end Cslib.MachineLearning.BucketEliminationTests
