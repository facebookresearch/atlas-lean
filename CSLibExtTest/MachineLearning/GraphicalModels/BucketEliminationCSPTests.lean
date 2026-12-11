/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.BucketEliminationCSP
public import CSLibExt.Algorithms.Lean.CSP.StrongConsistency
public import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for binary-CSP bucket elimination
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.GraphicalModels.BucketEliminationCSPTests

open Finset
open Cslib.MachineLearning.GraphicalModels.BucketElimination
open Cslib.MachineLearning.GraphicalModels.BucketEliminationCSP

/-- Variables `U = 0`, `V = 1`, `X = 2` as `Fin 3`. -/
abbrev Var3 := Fin 3

/-- Values `0, 1` as `Fin 2`. -/
abbrev Val2 := Fin 2

/-- Identity order on three variables, fully defined. -/
def varOrder3 : Var3 ≃ Fin 3 :=
  Equiv.refl (Fin 3)

/-- Equality network `U = X` and `V = X`: four directed arcs with distinct endpoints. -/
def eqCSP : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP Var3 Val2 where
  arcs := [(0, 2), (2, 0), (1, 2), (2, 1)]
  allowed x y a b :=
    match x, y with
    | 0, 2 => decide (a = b)
    | 2, 0 => decide (a = b)
    | 1, 2 => decide (a = b)
    | 2, 1 => decide (a = b)
    | _, _ => true

/-- Three-domain family `{0, 1}` at every variable. -/
def fam3 : Var3 → Finset Val2 := fun _ => {0, 1}

/-- Membership proof for value `0`. -/
def mem0 : (0 : Val2) ∈ fam3 0 := by decide

/-- Membership proof for value `1`. -/
def mem1 : (1 : Val2) ∈ fam3 1 := by decide

/-- Good explicit assignment `U = 0, V = 0, X = 0`. -/
def goodAssign : (v : Var3) → ↥(fam3 v) :=
  fun v => match v with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨0, by decide⟩

/-- Bad explicit assignment `U = 0, V = 1, X = 0`. -/
def badAssign : (v : Var3) → ↥(fam3 v) :=
  fun v => match v with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨0, by decide⟩

/-- Erasure of the good assignment to plain values. -/
def goodVal : Var3 → Val2 :=
  fun v => (goodAssign v).val

/-- Erasure of the bad assignment to plain values. -/
def badVal : Var3 → Val2 :=
  fun v => (badAssign v).val

/-- SAT coloring: triangle with three colors. -/
def triColorSAT : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 3) (Fin 3) where
  arcs := [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)]
  allowed _ _ a b := decide (a ≠ b)

/-- UNSAT restriction: triangle with one color. -/
def triColorUNSAT1 : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 3) (Fin 1) where
  arcs := [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)]
  allowed _ _ _ _ := false

/-- UNSAT restriction: triangle with two colors. -/
def triColorUNSAT2 : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 3) (Fin 2) where
  arcs := [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)]
  allowed _ _ a b := decide (a ≠ b)

/-- Repeated-arc family: same arc twice. -/
def repeatCSP : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 2) (Fin 2) where
  arcs := [(0, 1), (0, 1)]
  allowed _ _ a b := decide (a ≠ b)

/-- Self-arc family. -/
def selfCSP : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 1) (Fin 2) where
  arcs := [(0, 0)]
  allowed _ _ a b := decide (a = b)

/-- Reversed-arc family. -/
def revCSP : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 2) (Fin 2) where
  arcs := [(0, 1), (1, 0)]
  allowed _ _ a b := decide (a ≠ b)

/-- Empty network on no variables. -/
def emptyNet : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 0) (Fin 2) where
  arcs := []
  allowed x _ _ _ := Fin.elim0 x

/-- Singleton network: one variable, one self-arc, singleton domain. -/
def singleCSP : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 1) (Fin 1) where
  arcs := [(0, 0)]
  allowed _ _ a b := decide (a = b)

/-- Singleton domain family. -/
def singleFam : Fin 1 → Finset (Fin 1) := fun _ => {0}

/-- Singleton probe assignment. -/
def singleAssign : (v : Fin 1) → ↥(singleFam v) :=
  fun _ => ⟨0, by simp [singleFam]⟩

/-- Singleton order. -/
def singleOrder : Fin 1 ≃ Fin 1 :=
  Equiv.refl (Fin 1)

/-- Identity coloring probe as a dependent assignment for the SAT triangle. -/
def idColorAssign : (v : Fin 3) → ↥((fun _ => ({0, 1, 2} : Finset (Fin 3))) v) :=
  fun v => ⟨v, by fin_cases v <;> decide⟩

/-- The empty-variable network is solved by the vacuous assignment. -/
theorem empty_net_solution :
    Cslib.Algorithms.Lean.ArcConsistency.IsSolution emptyNet (fun v => Fin.elim0 v)
      (fun v => Fin.elim0 v) := by
  constructor
  · intro x
    exact Fin.elim0 x
  · intro e he
    simp [emptyNet] at he

/-- No original arc lies wholly inside `{U, V} = {0, 1}`. -/
theorem no_arc_inside_UV :
    ∀ e ∈ eqCSP.arcs, ¬ (e.1 = 0 ∨ e.1 = 1) ∨ ¬ (e.2 = 0 ∨ e.2 = 1) := by
  decide

/-- Good probe satisfies every stored arc condition. -/
theorem good_probe_sat :
    ∀ e ∈ eqCSP.arcs, eqCSP.allowed e.1 e.2 (goodVal e.1) (goodVal e.2) = true := by
  decide

/-- Bad probe fails the `V = X` arc. -/
theorem bad_probe_fails :
    ∃ e ∈ eqCSP.arcs, eqCSP.allowed e.1 e.2 (badVal e.1) (badVal e.2) = false := by
  exact ⟨(1, 2), by decide, by decide⟩

/-- Bad prefix satisfies stored buckets at length 1 with its dependent assignment. -/
theorem bad_prefix_sat_one :
    PrefixSat eqCSP fam3 3 varOrder3 badAssign 1 := by
  intro w hw f hf
  have h0 : bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) 0 =
    [message 1 (bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) 1)] := by
    rfl
  fin_cases w
  · have hf' : f ∈ bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) (0 : Fin 3) := hf
    rw [h0] at hf'
    simp at hf'
    subst hf'
    decide
  · simp [varOrder3] at hw
  · simp [varOrder3] at hw

/-- Bad prefix does not satisfy stored buckets at length 2 with its dependent assignment. -/
theorem bad_prefix_fail_two :
    ¬ PrefixSat eqCSP fam3 3 varOrder3 badAssign 2 := by
  intro h
  have h1 : bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) 1 =
    [message 2 (bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) 2)] := by
    rfl
  have hlt : (varOrder3 1).val < 2 := by
    decide
  have hmem : message 2 (bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) 2) ∈
    bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) 1 := by
    rw [h1]
    simp
  have heq := h 1 hlt _ hmem
  have hzero : (message 2 (bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) 2)).fn badAssign = 0 := by
    decide
  rw [hzero] at heq
  have h01 : (0 : BoolSemiring) ≠ 1 := by
    decide
  exact h01 heq

/-- No value of `X` solves when `U = 0` and `V = 1`. -/
theorem no_extend_bad_UV :
    ∀ x : ↥(fam3 2),
      ¬ Cslib.Algorithms.Lean.ArcConsistency.IsSolution eqCSP fam3
        (fun v => match v with
          | 0 => (0 : Val2)
          | 1 => (1 : Val2)
          | 2 => (x : Val2)) := by
  intro x hx
  have h02 := hx.2 (0, 2) (by decide)
  have h12 := hx.2 (1, 2) (by decide)
  simp [eqCSP] at h02 h12
  have hcontra : (0 : Val2) = 1 := h02.trans h12.symm
  have hne : (0 : Val2) ≠ 1 := by
    decide
  exact hne hcontra

/-- Rank-1-to-2 extension: the good dependent prefix at rank 1 extends to rank 2. -/
theorem good_extend_one_two :
    PrefixSat eqCSP fam3 3 varOrder3 goodAssign 1 →
      PrefixSat eqCSP fam3 3 varOrder3 goodAssign 2 := by
  intro h w hw f hf
  have h1 : bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) 1 =
    [message 2 (bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) 2)] := by
    rfl
  fin_cases w
  · have hlt : (varOrder3 0).val < 1 := by
      decide
    exact h 0 hlt f hf
  · have hf' : f ∈ bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) (1 : Fin 3) := hf
    rw [h1] at hf'
    simp at hf'
    subst hf'
    decide
  · simp [varOrder3] at hw

/-- Rank-2-to-3 extension: the good dependent prefix at rank 2 extends to a full solution. -/
theorem good_extend_two_three :
    PrefixSat eqCSP fam3 3 varOrder3 goodAssign 2 →
      PrefixSat eqCSP fam3 3 varOrder3 goodAssign 3 ∧
        Cslib.Algorithms.Lean.ArcConsistency.IsSolution eqCSP fam3 goodVal := by
  intro h
  have hX : bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) 2 =
    [(arcFactor (R := BoolSemiring) eqCSP fam3 (0, 2)),
      (arcFactor (R := BoolSemiring) eqCSP fam3 (2, 0)),
      (arcFactor (R := BoolSemiring) eqCSP fam3 (1, 2)),
      (arcFactor (R := BoolSemiring) eqCSP fam3 (2, 1))] := by
    rfl
  refine ⟨?_, ?_⟩
  · intro w hw f hf
    fin_cases w
    · have hlt : (varOrder3 0).val < 2 := by
        decide
      exact h 0 hlt f hf
    · have hlt : (varOrder3 1).val < 2 := by
        decide
      exact h 1 hlt f hf
    · have hf' : f ∈ bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) (2 : Fin 3) := hf
      rw [hX] at hf'
      simp at hf'
      rcases hf' with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨?_, ?_⟩
    · intro v
      fin_cases v <;> decide
    · intro e he
      exact good_probe_sat e he

/-- True extension `U = 0, V = 0, X = 0` is a solution and extends the length-1 prefix. -/
theorem good_extends_prefix :
    PrefixSat eqCSP fam3 3 varOrder3 goodAssign 1 ∧
      Cslib.Algorithms.Lean.ArcConsistency.IsSolution eqCSP fam3 goodVal := by
  have h0 : bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) 0 =
    [message 1 (bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) 1)] := by
    rfl
  refine ⟨?_, ?_⟩
  · intro w hw f hf
    fin_cases w
    · have hf' : f ∈ bucket varOrder3 (cspFactors (R := BoolSemiring) eqCSP fam3) (0 : Fin 3) := hf
      rw [h0] at hf'
      simp at hf'
      subst hf'
      decide
    · simp [varOrder3] at hw
    · simp [varOrder3] at hw
  · refine ⟨?_, ?_⟩
    · intro v
      fin_cases v <;> decide
    · intro e he
      exact good_probe_sat e he

/-- The listed arc count is 2 and the finset of distinct directed arc entries has cardinality 1. -/
theorem repeat_list_vs_edge :
    repeatCSP.arcs.length = 2 ∧ repeatCSP.arcs.toFinset.card = 1 := by
  decide

/-- Reversed arcs: two distinct directed list entries but one undirected constraint-graph edge. -/
theorem rev_list_vs_edge :
    revCSP.arcs.length = 2 ∧ revCSP.arcs.toFinset.card = 2 ∧
      (Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP.constraintGraph revCSP).edgeSet.ncard = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  have h01 : (0, 1) ∈ revCSP.arcs := by decide
  have h10 : (1, 0) ∈ revCSP.arcs := by decide
  have htop : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP.constraintGraph revCSP = ⊤ := by
    ext x y
    fin_cases x <;> fin_cases y <;> decide
  classical
  rw [htop, ← SimpleGraph.coe_edgeFinset (⊤ : SimpleGraph (Fin 2)), Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  decide

/-- Self-arc indicator true on equal colors and false on distinct colors. -/
theorem self_arc_indicator :
    selfCSP.allowed 0 0 0 0 = true ∧ selfCSP.allowed 0 0 0 1 = false := by
  decide

/-- Semiring OR: `1 + 1 = 1`. -/
theorem semiring_or_idem :
    (1 : BoolSemiring) + 1 = 1 := by
  rfl

/-- Semiring AND: `true * false = false` via `1 * 0 = 0`. -/
theorem semiring_and_absorb :
    (1 : BoolSemiring) * 0 = 0 := by
  rfl

/-- SAT triangle marginal equals one. -/
theorem color_sat_marginal :
    fullMarginal (cspFactors (R := BoolSemiring) triColorSAT (fun _ => {0, 1, 2})) = 1 := by
  rw [bool_fullMarginal_eq_one_iff]
  exact ⟨fun v => v, fun v => by fin_cases v <;> decide, by decide⟩

/-- Identity probe on the SAT triangle: each directed arc sees distinct colors. -/
theorem color_sat_probe :
    ∀ e ∈ triColorSAT.arcs,
      triColorSAT.allowed e.1 e.2 ((fun v : Fin 3 => v) e.1)
        ((fun v : Fin 3 => v) e.2) = true := by
  decide

/-- Generic Boolean eliminator at a genuine SAT dependent probe equals one. -/
theorem color_sat_elim_probe :
    bucketElim (Equiv.refl (Fin 3))
      (cspFactors (R := BoolSemiring) triColorSAT (fun _ => ({0, 1, 2} : Finset (Fin 3))))
      idColorAssign = 1 := by
  rw [bucketElim_eq_fullMarginal_csp]
  exact color_sat_marginal

/-- UNSAT one-color triangle marginal equals zero. -/
theorem color_unsat1_marginal :
    fullMarginal (cspFactors (R := BoolSemiring) triColorUNSAT1 (fun _ => {0})) = 0 := by
  have hne : fullMarginal (cspFactors (R := BoolSemiring) triColorUNSAT1 (fun _ => {0})) ≠ 1 := by
    intro hcon
    obtain ⟨σ, hσ⟩ := (bool_fullMarginal_eq_one_iff triColorUNSAT1 _).mp hcon
    have h01 := hσ.2 (0, 1) (by decide)
    simp [triColorUNSAT1] at h01
  cases h : fullMarginal (cspFactors (R := BoolSemiring) triColorUNSAT1 (fun _ => {0})) with
  | mk v =>
    cases v with
    | false => rfl
    | true => exact (hne h).elim

/-- UNSAT two-color triangle marginal equals zero. -/
theorem color_unsat2_marginal :
    fullMarginal (cspFactors (R := BoolSemiring) triColorUNSAT2 (fun _ => {0, 1})) = 0 := by
  have hne : fullMarginal (cspFactors (R := BoolSemiring) triColorUNSAT2 (fun _ => {0, 1})) ≠ 1 := by
    intro hcon
    obtain ⟨σ, hσ⟩ := (bool_fullMarginal_eq_one_iff triColorUNSAT2 _).mp hcon
    have hp : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a ≠ c → False := by decide
    have h01 := hσ.2 (0, 1) (by decide)
    have h12 := hσ.2 (1, 2) (by decide)
    have h02 := hσ.2 (0, 2) (by decide)
    simp only [triColorUNSAT2] at h01 h12 h02
    exact hp (σ 0) (σ 1) (σ 2) (of_decide_eq_true h01) (of_decide_eq_true h12) (of_decide_eq_true h02)
  cases h : fullMarginal (cspFactors (R := BoolSemiring) triColorUNSAT2 (fun _ => {0, 1})) with
  | mk v =>
    cases v with
    | false => rfl
    | true => exact (hne h).elim

/-- Generic Boolean eliminator at a genuine UNSAT dependent probe equals zero. -/
theorem color_unsat2_elim_probe :
    bucketElim (Equiv.refl (Fin 3))
      (cspFactors (R := BoolSemiring) triColorUNSAT2 (fun _ => ({0, 1} : Finset (Fin 2))))
      (fun _ => ⟨0, by simp⟩) = 0 := by
  rw [bucketElim_eq_fullMarginal_csp]
  exact color_unsat2_marginal

/-- Empty variables with empty network: marginal is one. -/
theorem empty_vars_marginal_one :
    fullMarginal (cspFactors (R := BoolSemiring) emptyNet (fun v => Fin.elim0 v)) = 1 := by
  rw [bool_fullMarginal_eq_one_iff]
  exact ⟨fun v => Fin.elim0 v, empty_net_solution⟩

/-- Nonempty variables with an empty domain: marginal is zero. -/
theorem nonempty_empty_domain_marginal_zero :
    fullMarginal (cspFactors (R := BoolSemiring) singleCSP (fun _ => (∅ : Finset (Fin 1)))) = 0 := by
  exact fullMarginal_zero_of_empty_domain singleCSP _ 0 rfl

/-- Singleton cost: compiled singleton network eliminates within time five. -/
theorem single_time_le_five :
    (bucketElimM singleOrder
      (cspFactors (R := BoolSemiring) singleCSP singleFam) singleAssign).time ≤ 5 := by
  have hk : ∀ v, Fintype.card (Dom singleFam v) ≤ 1 := by
    intro v
    fin_cases v
    decide
  have h := bucketElimM_time_csp singleCSP singleFam 1 singleOrder singleAssign hk
  have harcs : singleCSP.arcs.length = 1 := rfl
  rw [harcs] at h
  simpa using h

/-- Five-vertex two-color Dechter network: `A=0, B=1, C=2, D=3, E=4` with both directed
  arcs per cycle edge `A–B–C–E–D–A`. -/
def dechterCSP : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 5) (Fin 2) where
  arcs := [(0, 1), (1, 0), (1, 2), (2, 1), (2, 4), (4, 2), (4, 3), (3, 4), (3, 0), (0, 3)]
  allowed _ _ a b := decide (a ≠ b)

/-- Rank order `A, B, D, C, E`: swap of labels `2` and `3`. -/
def dechterOrder : Fin 5 ≃ Fin 5 :=
  Equiv.swap 2 3

/-- Two-color domain family for the Dechter network. -/
def dechterFam2 : Fin 5 → Finset (Fin 2) := fun _ => {0, 1}

/-- Three-color Dechter network on the same five-cycle. -/
def dechterCSP3 : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 5) (Fin 3) where
  arcs := [(0, 1), (1, 0), (1, 2), (2, 1), (2, 4), (4, 2), (4, 3), (3, 4), (3, 0), (0, 3)]
  allowed _ _ a b := decide (a ≠ b)

/-- Three-color domain family. -/
def dechterFam3 : Fin 5 → Finset (Fin 3) := fun _ => {0, 1, 2}

/-- Dechter three-color witness `A,B,C,D,E = 0,1,0,2,1` as plain values. -/
def dechterWitness3 : Fin 5 → Fin 3 :=
  fun v => match v with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | 4 => 1

/-- Dependent probe for the three-color witness. -/
def dechterAssign3 : (v : Fin 5) → ↥(dechterFam3 v) :=
  fun v => match v with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨1, by decide⟩

/-- Compiled two-color factor list for the five-cycle. -/
noncomputable abbrev dechterFactors2 : List (Factor (fun v => ↥(dechterFam2 v)) BoolSemiring) :=
  cspFactors (R := BoolSemiring) dechterCSP dechterFam2

/-- Stored bucket of a given vertex under the book order. -/
noncomputable abbrev dechterBucket (v : Fin 5) : List (Factor (fun v => ↥(dechterFam2 v)) BoolSemiring) :=
  bucket dechterOrder dechterFactors2 v

/-- Emitted message at a given vertex under the book order. -/
noncomputable abbrev dechterMsg (v : Fin 5) : Factor (fun v => ↥(dechterFam2 v)) BoolSemiring :=
  message v (bucket dechterOrder dechterFactors2 v)

/-- Compiled three-color factor list for the five-cycle. -/
noncomputable abbrev dechterFactors3 : List (Factor (fun v => ↥(dechterFam3 v)) BoolSemiring) :=
  cspFactors (R := BoolSemiring) dechterCSP3 dechterFam3

/-- The five-cycle uses ten directed arcs, two per undirected edge. -/
theorem dechter_arcs_ten :
    dechterCSP.arcs.length = 10 ∧ dechterCSP3.arcs.length = 10 := by
  decide

/-- Bucket at vertex `4` (`E`) holds exactly the four original factors from
  arcs `(2,4)`, `(4,2)`, `(4,3)`, `(3,4)`. -/
theorem dechter_bucketE_mem :
    (bucket dechterOrder dechterFactors2 4).length = 4 ∧
      (∀ f ∈ bucket dechterOrder dechterFactors2 4, f ∈ dechterFactors2) ∧
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (2, 4)) ∈
        bucket dechterOrder dechterFactors2 4 ∧
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (4, 2)) ∈
        bucket dechterOrder dechterFactors2 4 ∧
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (4, 3)) ∈
        bucket dechterOrder dechterFactors2 4 ∧
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (3, 4)) ∈
        bucket dechterOrder dechterFactors2 4 ∧
      List.Perm (bucket dechterOrder dechterFactors2 4)
        [(arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (2, 4)),
          (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (4, 2)),
          (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (4, 3)),
          (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (3, 4))] := by
  have hEq : bucket dechterOrder dechterFactors2 4 =
    [(arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (2, 4)),
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (4, 2)),
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (4, 3)),
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (3, 4))] := by
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEq]
    rfl
  · intro f hf
    rw [hEq] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact List.mem_map.mpr ⟨(2, 4), by decide, rfl⟩
    · exact List.mem_map.mpr ⟨(4, 2), by decide, rfl⟩
    · exact List.mem_map.mpr ⟨(4, 3), by decide, rfl⟩
    · exact List.mem_map.mpr ⟨(3, 4), by decide, rfl⟩
  · rw [hEq]
    exact List.mem_cons_self
  · rw [hEq]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [hEq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [hEq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · rw [hEq]

/-- Stored `C` bucket contains the original directed `C–B` factors plus `E`'s message. -/
theorem dechter_bucketC_contents :
    (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (2, 1)) ∈ dechterBucket 2 ∧
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (1, 2)) ∈ dechterBucket 2 ∧
      dechterMsg 4 ∈ dechterBucket 2 := by
  have hEq : dechterBucket 2 =
    [(arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (1, 2)),
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (2, 1)),
      dechterMsg 4] := by
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hEq]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [hEq]
    exact List.mem_cons_self
  · rw [hEq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Stored `D` bucket contains the original directed `D–A` factors plus the preceding message. -/
theorem dechter_bucketD_contents :
    (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (3, 0)) ∈ dechterBucket 3 ∧
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (0, 3)) ∈ dechterBucket 3 ∧
      dechterMsg 2 ∈ dechterBucket 3 := by
  have hEq : dechterBucket 3 =
    [(arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (3, 0)),
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (0, 3)),
      dechterMsg 2] := by
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hEq]
    exact List.mem_cons_self
  · rw [hEq]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [hEq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Stored `B` bucket contains the original directed `B–A` factors plus the preceding message. -/
theorem dechter_bucketB_contents :
    (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (1, 0)) ∈ dechterBucket 1 ∧
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (0, 1)) ∈ dechterBucket 1 ∧
      dechterMsg 3 ∈ dechterBucket 1 := by
  have hEq : dechterBucket 1 =
    [(arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (0, 1)),
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (1, 0)),
      dechterMsg 3] := by
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hEq]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [hEq]
    exact List.mem_cons_self
  · rw [hEq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Final `A` bucket contains the zero `B` message, so no assignment passes. -/
theorem dechter_bucketA_zero_mem :
    dechterMsg 1 ∈ dechterBucket 0 ∧
      ∀ y : ∀ v, Dom dechterFam2 v, (dechterMsg 1).fn y = 0 := by
  have hA : dechterBucket 0 = [dechterMsg 1] := by rfl
  have hScope : (dechterMsg 1).scope = {0} := by rfl
  have hbase : ∀ f ∈ dechterFactors2, f.WellScoped :=
    fun f hf => cspFactors_wellScoped dechterCSP dechterFam2 f hf
  have helim : ∀ (P : List (Factor (fun v => Dom dechterFam2 v) BoolSemiring)) (v : Fin 5),
      (∀ f ∈ P, f.WellScoped) → ∀ f ∈ eliminate v P, f.WellScoped := by
    intro P v hP f hf
    simp only [eliminate, List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · exact hP f (List.mem_of_mem_filter hf)
    · exact wellScoped_message v (fun g hg => hP g (List.mem_of_mem_filter hg))
  have hpend : ∀ (l : List (Fin 5)) (P : List (Factor (fun v => Dom dechterFam2 v) BoolSemiring)),
      (∀ f ∈ P, f.WellScoped) → ∀ f ∈ l.foldl (fun P i => eliminate (dechterOrder.symm i) P) P, f.WellScoped := by
    intro l
    induction l with
    | nil => intro P hP f hf; exact hP f hf
    | cons i t ih => intro P hP f hf; exact ih _ (helim _ _ hP) f hf
  have hwellB : ∀ f ∈ dechterBucket 1, f.WellScoped := by
    intro f hf
    have hmem : f ∈ pendingAt dechterOrder dechterFactors2 1 := List.mem_of_mem_filter hf
    exact hpend _ _ hbase f hmem
  have hmsgW : (dechterMsg 1).WellScoped := wellScoped_message 1 hwellB
  refine ⟨by rw [hA]; exact List.mem_cons_self, fun y => ?_⟩
  let base : ∀ v, Dom dechterFam2 v := fun _ => ⟨0, by simp [dechterFam2]⟩
  let ha : ∀ a : Fin 2, a ∈ dechterFam2 0 := fun a => by fin_cases a <;> decide
  let rep : Fin 2 → ∀ v, Dom dechterFam2 v :=
    fun a => Function.update base 0 ⟨a, ha a⟩
  have hrep0 : ∀ a : Fin 2, (rep a 0).val = a := by intro a; simp [rep]
  have hagree : ∀ i ∈ (↑(dechterMsg 1).scope : Set (Fin 5)), rep (y 0).val i = y i := by
    intro i hi
    rw [hScope, Finset.mem_coe, Finset.mem_singleton] at hi
    subst hi
    exact Subtype.ext (hrep0 _)
  have heq : (dechterMsg 1).fn y = (dechterMsg 1).fn (rep (y 0).val) := (hmsgW hagree).symm
  have htab : ∀ a : Fin 2, (dechterMsg 1).fn (rep a) = 0 := by
    intro a
    fin_cases a <;> simp only [rep, base, ha] <;> decide
  rw [heq]
  exact htab _

/-- Eliminating `E` yields scope `{C, D}` with value `1` iff `C = D`. -/
theorem dechter_msgE_scope_val :
    (dechterMsg 4).scope = {2, 3} ∧
      ∀ y : ∀ v, Dom dechterFam2 v,
        (dechterMsg 4).fn y = 1 ↔ (y 2).val = (y 3).val := by
  have hScope : (dechterMsg 4).scope = {2, 3} := by rfl
  refine ⟨hScope, fun y => ?_⟩
  have hmem2 : ∀ f ∈ bucket dechterOrder dechterFactors2 4, f ∈ dechterFactors2 :=
    (dechter_bucketE_mem).2.1
  have hwell : ∀ f ∈ bucket dechterOrder dechterFactors2 4, f.WellScoped :=
    fun f hf => cspFactors_wellScoped dechterCSP dechterFam2 f (hmem2 f hf)
  have hmsgW : (dechterMsg 4).WellScoped := wellScoped_message 4 hwell
  let base : ∀ v, Dom dechterFam2 v := fun _ => ⟨0, by simp [dechterFam2]⟩
  let ha : ∀ a : Fin 2, a ∈ dechterFam2 2 := fun a => by fin_cases a <;> decide
  let hb : ∀ b : Fin 2, b ∈ dechterFam2 3 := fun b => by fin_cases b <;> decide
  let rep : Fin 2 → Fin 2 → ∀ v, Dom dechterFam2 v :=
    fun a b => Function.update (Function.update base 2 ⟨a, ha a⟩) 3 ⟨b, hb b⟩
  have h23 : (2 : Fin 5) ≠ 3 := by decide
  have hrep2 : ∀ a b : Fin 2, (rep a b 2).val = a := by intro a b; simp [rep, h23]
  have hrep3 : ∀ a b : Fin 2, (rep a b 3).val = b := by intro a b; simp [rep]
  have hagree : ∀ i ∈ (↑(dechterMsg 4).scope : Set (Fin 5)),
      rep (y 2).val (y 3).val i = y i := by
    intro i hi
    rw [hScope, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Subtype.ext (hrep2 _ _)
    · exact Subtype.ext (hrep3 _ _)
  have heq : (dechterMsg 4).fn y = (dechterMsg 4).fn (rep (y 2).val (y 3).val) :=
    (hmsgW hagree).symm
  have htab : ∀ a b : Fin 2, (dechterMsg 4).fn (rep a b) = 1 ↔ a = b := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [rep, base, ha, hb] <;> decide
  rw [heq]
  exact htab _ _

/-- Processing `C` yields scope `{B, D}` with value `1` iff `B ≠ D`. -/
theorem dechter_msgC_yields_ne :
    (dechterMsg 2).scope = {1, 3} ∧
      ∀ y : ∀ v, Dom dechterFam2 v,
        (dechterMsg 2).fn y = 1 ↔ (y 1).val ≠ (y 3).val := by
  have hScope : (dechterMsg 2).scope = {1, 3} := by rfl
  refine ⟨hScope, fun y => ?_⟩
  have hmemE : ∀ f ∈ bucket dechterOrder dechterFactors2 4, f ∈ dechterFactors2 :=
    (dechter_bucketE_mem).2.1
  have hwellE : ∀ f ∈ bucket dechterOrder dechterFactors2 4, f.WellScoped :=
    fun f hf => cspFactors_wellScoped dechterCSP dechterFam2 f (hmemE f hf)
  have hmsgEW : (dechterMsg 4).WellScoped := wellScoped_message 4 hwellE
  have hCeq : dechterBucket 2 =
    [(arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (1, 2)),
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (2, 1)),
      dechterMsg 4] := by rfl
  have hwellC : ∀ f ∈ dechterBucket 2, f.WellScoped := by
    intro f hf
    rw [hCeq] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact arcFactor_wellScoped dechterCSP dechterFam2 (1, 2)
    · exact arcFactor_wellScoped dechterCSP dechterFam2 (2, 1)
    · exact hmsgEW
  have hmsgW : (dechterMsg 2).WellScoped := wellScoped_message 2 hwellC
  let base : ∀ v, Dom dechterFam2 v := fun _ => ⟨0, by simp [dechterFam2]⟩
  let ha : ∀ a : Fin 2, a ∈ dechterFam2 1 := fun a => by fin_cases a <;> decide
  let hb : ∀ b : Fin 2, b ∈ dechterFam2 3 := fun b => by fin_cases b <;> decide
  let rep : Fin 2 → Fin 2 → ∀ v, Dom dechterFam2 v :=
    fun a b => Function.update (Function.update base 1 ⟨a, ha a⟩) 3 ⟨b, hb b⟩
  have h13 : (1 : Fin 5) ≠ 3 := by decide
  have hrep1 : ∀ a b : Fin 2, (rep a b 1).val = a := by intro a b; simp [rep, h13]
  have hrep3 : ∀ a b : Fin 2, (rep a b 3).val = b := by intro a b; simp [rep]
  have hagree : ∀ i ∈ (↑(dechterMsg 2).scope : Set (Fin 5)),
      rep (y 1).val (y 3).val i = y i := by
    intro i hi
    rw [hScope, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Subtype.ext (hrep1 _ _)
    · exact Subtype.ext (hrep3 _ _)
  have heq : (dechterMsg 2).fn y = (dechterMsg 2).fn (rep (y 1).val (y 3).val) :=
    (hmsgW hagree).symm
  have htab : ∀ a b : Fin 2, (dechterMsg 2).fn (rep a b) = 1 ↔ a ≠ b := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [rep, base, ha, hb] <;> decide
  rw [heq]
  exact htab _ _

/-- Processing `D` yields scope `{A, B}` with value `1` iff `A = B`. -/
theorem dechter_msgD_yields_eq :
    (dechterMsg 3).scope = {0, 1} ∧
      ∀ y : ∀ v, Dom dechterFam2 v,
        (dechterMsg 3).fn y = 1 ↔ (y 0).val = (y 1).val := by
  have hScope : (dechterMsg 3).scope = {0, 1} := by rfl
  refine ⟨hScope, fun y => ?_⟩
  have hmemE : ∀ f ∈ bucket dechterOrder dechterFactors2 4, f ∈ dechterFactors2 :=
    (dechter_bucketE_mem).2.1
  have hwellE : ∀ f ∈ bucket dechterOrder dechterFactors2 4, f.WellScoped :=
    fun f hf => cspFactors_wellScoped dechterCSP dechterFam2 f (hmemE f hf)
  have hmsgEW : (dechterMsg 4).WellScoped := wellScoped_message 4 hwellE
  have hCeq : dechterBucket 2 =
    [(arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (1, 2)),
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (2, 1)),
      dechterMsg 4] := by rfl
  have hwellC : ∀ f ∈ dechterBucket 2, f.WellScoped := by
    intro f hf
    rw [hCeq] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact arcFactor_wellScoped dechterCSP dechterFam2 (1, 2)
    · exact arcFactor_wellScoped dechterCSP dechterFam2 (2, 1)
    · exact hmsgEW
  have hmsgCW : (dechterMsg 2).WellScoped := wellScoped_message 2 hwellC
  have hDeq : dechterBucket 3 =
    [(arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (3, 0)),
      (arcFactor (R := BoolSemiring) dechterCSP dechterFam2 (0, 3)),
      dechterMsg 2] := by rfl
  have hwellD : ∀ f ∈ dechterBucket 3, f.WellScoped := by
    intro f hf
    rw [hDeq] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact arcFactor_wellScoped dechterCSP dechterFam2 (3, 0)
    · exact arcFactor_wellScoped dechterCSP dechterFam2 (0, 3)
    · exact hmsgCW
  have hmsgW : (dechterMsg 3).WellScoped := wellScoped_message 3 hwellD
  let base : ∀ v, Dom dechterFam2 v := fun _ => ⟨0, by simp [dechterFam2]⟩
  let ha : ∀ a : Fin 2, a ∈ dechterFam2 0 := fun a => by fin_cases a <;> decide
  let hb : ∀ b : Fin 2, b ∈ dechterFam2 1 := fun b => by fin_cases b <;> decide
  let rep : Fin 2 → Fin 2 → ∀ v, Dom dechterFam2 v :=
    fun a b => Function.update (Function.update base 0 ⟨a, ha a⟩) 1 ⟨b, hb b⟩
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have hrep0 : ∀ a b : Fin 2, (rep a b 0).val = a := by intro a b; simp [rep, h01]
  have hrep1 : ∀ a b : Fin 2, (rep a b 1).val = b := by intro a b; simp [rep]
  have hagree : ∀ i ∈ (↑(dechterMsg 3).scope : Set (Fin 5)),
      rep (y 0).val (y 1).val i = y i := by
    intro i hi
    rw [hScope, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Subtype.ext (hrep0 _ _)
    · exact Subtype.ext (hrep1 _ _)
  have heq : (dechterMsg 3).fn y = (dechterMsg 3).fn (rep (y 0).val (y 1).val) :=
    (hmsgW hagree).symm
  have htab : ∀ a b : Fin 2, (dechterMsg 3).fn (rep a b) = 1 ↔ a = b := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [rep, base, ha, hb] <;> decide
  rw [heq]
  exact htab _ _

/-- Processing `B` is identically zero on scope `{A}`. -/
theorem dechter_msgB_zero :
    (dechterMsg 1).scope = {0} ∧
      ∀ y : ∀ v, Dom dechterFam2 v, (dechterMsg 1).fn y = 0 := by
  refine ⟨by rfl, fun y => dechter_bucketA_zero_mem.2 y⟩

/-- The rank-zero bucket emits the identically zero message. -/
theorem dechter_msgA_zero :
    ∀ y : ∀ v, Dom dechterFam2 v, (dechterMsg 0).fn y = 0 := by
  intro y
  have hA : dechterBucket 0 = [dechterMsg 1] := by rfl
  have hB : ∀ z : ∀ v, Dom dechterFam2 v, (dechterMsg 1).fn z = 0 :=
    dechter_bucketA_zero_mem.2
  have hfn : (dechterMsg 0).fn y =
      ∑ a : Dom dechterFam2 0, ((dechterBucket 0).map fun f => f.fn (Function.update y 0 a)).prod := by
    rfl
  rw [hfn, hA]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [List.map_cons, List.map_nil]
  have hone : (dechterMsg 1).fn (Function.update y 0 a) = 0 := hB _
  simp [hone]

/-- The two-color evaluator itself yields zero at every dependent probe. -/
theorem dechter_elim2_zero :
    ∀ (order : Fin 5 ≃ Fin 5) (y : ∀ v, Dom dechterFam2 v),
      bucketElim order dechterFactors2 y = 0 := by
  have hmarg : fullMarginal (cspFactors (R := BoolSemiring) dechterCSP dechterFam2) = 0 := by
    have hne : fullMarginal (cspFactors (R := BoolSemiring) dechterCSP dechterFam2) ≠ 1 := by
      intro hcon
      obtain ⟨σ, hσ⟩ := (bool_fullMarginal_eq_one_iff dechterCSP dechterFam2).mp hcon
      have h01 := hσ.2 (0, 1) (by decide)
      have h12 := hσ.2 (1, 2) (by decide)
      have h24 := hσ.2 (2, 4) (by decide)
      have h43 := hσ.2 (4, 3) (by decide)
      have h30 := hσ.2 (3, 0) (by decide)
      simp only [dechterCSP] at h01 h12 h24 h43 h30
      have htriage : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by
        decide
      have hAC : σ 0 = σ 2 := htriage _ _ _ (of_decide_eq_true h01) (of_decide_eq_true h12)
      have hCD : σ 2 = σ 3 := htriage _ _ _ (of_decide_eq_true h24) (of_decide_eq_true h43)
      have hAD : σ 0 = σ 3 := hAC.trans hCD
      exact (of_decide_eq_true h30) hAD.symm
    cases h : fullMarginal (cspFactors (R := BoolSemiring) dechterCSP dechterFam2) with
    | mk v =>
      cases v with
      | false => rfl
      | true => exact (hne h).elim
  intro order y
  have h := bucketElim_eq_fullMarginal_csp (R := BoolSemiring) dechterCSP dechterFam2 5 order y
  have h2 : bucketElim order (cspFactors (R := BoolSemiring) dechterCSP dechterFam2) y = 0 := by
    rw [h]
    exact hmarg
  exact h2

/-- The Boolean full marginal is zero for the two-color five-cycle. -/
theorem dechter_bool_zero :
    fullMarginal (cspFactors (R := BoolSemiring) dechterCSP dechterFam2) = 0 := by
  have h0 : bucketElim (Equiv.refl (Fin 5)) (cspFactors (R := BoolSemiring) dechterCSP dechterFam2) (fun _ => ⟨0, by simp [dechterFam2]⟩) = 0 :=
    dechter_elim2_zero _ _
  rw [bucketElim_eq_fullMarginal_csp] at h0
  exact h0

/-- No assignment solves the two-color Dechter network. -/
theorem dechter_no_solution :
    ¬ ∃ σ : Fin 5 → Fin 2,
      Cslib.Algorithms.Lean.ArcConsistency.IsSolution dechterCSP dechterFam2 σ := by
  intro hcon
  obtain ⟨σ, hσ⟩ := hcon
  have h1 : fullMarginal (cspFactors (R := BoolSemiring) dechterCSP dechterFam2) = 1 :=
    (bool_fullMarginal_eq_one_iff dechterCSP dechterFam2).mpr ⟨σ, hσ⟩
  rw [dechter_bool_zero] at h1
  have h01 : (0 : BoolSemiring) ≠ 1 := by
    decide
  exact h01 h1

/-- Three-color witness satisfies every stored directed arc. -/
theorem dechter_witness3_sat :
    ∀ e ∈ dechterCSP3.arcs,
      dechterCSP3.allowed e.1 e.2 (dechterWitness3 e.1) (dechterWitness3 e.2) = true := by
  decide

/-- Three-color witness is a genuine solution within domains. -/
theorem dechter_witness3_isSolution :
    Cslib.Algorithms.Lean.ArcConsistency.IsSolution dechterCSP3 dechterFam3 dechterWitness3 := by
  unfold Cslib.Algorithms.Lean.ArcConsistency.IsSolution
  decide

/-- Three-color natural full marginal counts `30` solutions. -/
theorem dechter_nat_thirty :
    fullMarginal (cspFactors (R := ℕ) dechterCSP3 dechterFam3) = 30 := by
  rw [nat_fullMarginal_eq_card_solutions]
  let mem3 : ∀ a : Fin 3, a ∈ ({0, 1, 2} : Finset (Fin 3)) := by
    intro a
    fin_cases a <;> decide
  let Pred : (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) → Prop :=
    fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 ≠ t.2.2.2.1 ∧ t.2.2.2.1 ≠ t.2.2.2.2 ∧ t.2.2.2.2 ≠ t.1
  letI hPredDec : DecidablePred Pred := fun _ => inferInstance
  let T := { t : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 // Pred t }
  letI hTinst : Fintype T := Subtype.fintype Pred
  have hFwd : ∀ (x : ∀ v, Dom dechterFam3 v),
      Cslib.Algorithms.Lean.ArcConsistency.IsSolution dechterCSP3 dechterFam3 (fun v => (x v).val) →
      Pred ((x 0).val, (x 1).val, (x 2).val, (x 4).val, (x 3).val) := by
    intro x hx
    obtain ⟨_, hall⟩ := hx
    have h01 := hall (0, 1) (by decide)
    have h10 := hall (1, 0) (by decide)
    have h12 := hall (1, 2) (by decide)
    have h21 := hall (2, 1) (by decide)
    have h24 := hall (2, 4) (by decide)
    have h42 := hall (4, 2) (by decide)
    have h43 := hall (4, 3) (by decide)
    have h34 := hall (3, 4) (by decide)
    have h30 := hall (3, 0) (by decide)
    have h03 := hall (0, 3) (by decide)
    simp only [dechterCSP3] at h01 h10 h12 h21 h24 h42 h43 h34 h30 h03
    refine ⟨of_decide_eq_true h01, of_decide_eq_true h12, of_decide_eq_true h24, of_decide_eq_true h43, of_decide_eq_true h30⟩
  have hBwd : ∀ t : T,
      Cslib.Algorithms.Lean.ArcConsistency.IsSolution dechterCSP3 dechterFam3
        (fun v => match v with | 0 => t.val.1 | 1 => t.val.2.1 | 2 => t.val.2.2.1 | 3 => t.val.2.2.2.2 | 4 => t.val.2.2.2.1) := by
    intro t
    obtain ⟨⟨a, b, c, e, d⟩, hP⟩ := t
    simp only [Pred] at hP
    obtain ⟨hAB, hBC, hCE, hED, hDA⟩ := hP
    constructor
    · intro v
      fin_cases v <;> simp only [dechterFam3] <;> exact mem3 _
    · intro q hq
      simp only [dechterCSP3, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [dechterCSP3, decide_eq_true_eq]
        exact hAB
      · simp only [dechterCSP3, decide_eq_true_eq]
        exact Ne.symm hAB
      · simp only [dechterCSP3, decide_eq_true_eq]
        exact hBC
      · simp only [dechterCSP3, decide_eq_true_eq]
        exact Ne.symm hBC
      · simp only [dechterCSP3, decide_eq_true_eq]
        exact hCE
      · simp only [dechterCSP3, decide_eq_true_eq]
        exact Ne.symm hCE
      · simp only [dechterCSP3, decide_eq_true_eq]
        exact hED
      · simp only [dechterCSP3, decide_eq_true_eq]
        exact Ne.symm hED
      · simp only [dechterCSP3, decide_eq_true_eq]
        exact hDA
      · simp only [dechterCSP3, decide_eq_true_eq]
        exact Ne.symm hDA
  let hEquiv : { x : (∀ v, Dom dechterFam3 v) //
      Cslib.Algorithms.Lean.ArcConsistency.IsSolution dechterCSP3 dechterFam3 (fun v => (x v).val) } ≃ T :=
    { toFun := fun x => ⟨((x.val 0).val, (x.val 1).val, (x.val 2).val, (x.val 4).val, (x.val 3).val), hFwd x.val x.property⟩
      invFun := fun t => ⟨(fun v => ⟨(match v with | 0 => t.val.1 | 1 => t.val.2.1 | 2 => t.val.2.2.1 | 3 => t.val.2.2.2.2 | 4 => t.val.2.2.2.1 : Fin 3),
        by fin_cases v <;> simp only [dechterFam3] <;> exact mem3 _⟩), by
        have hb := hBwd t
        simpa only using hb⟩
      left_inv := by
        rintro ⟨x, hx⟩
        apply Subtype.ext
        funext v
        fin_cases v <;> rfl
      right_inv := by
        rintro ⟨⟨a, b, c, e, d⟩, hP⟩
        rfl }
  let Q : Fin 3 → (Fin 3 × Fin 3 × Fin 3 × Fin 3) → Prop :=
    fun a q => a ≠ q.1 ∧ q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧ q.2.2.2 ≠ a
  letI hQdec : ∀ a, DecidablePred (Q a) := fun a _ => inferInstance
  let F := fun a => { q : Fin 3 × Fin 3 × Fin 3 × Fin 3 // Q a q }
  letI hFinst : ∀ a, Fintype (F a) := fun a => Subtype.fintype (Q a)
  let eSig : T ≃ (Σ a : Fin 3, F a) :=
    { toFun := fun t => ⟨t.val.1, ⟨(t.val.2.1, t.val.2.2.1, t.val.2.2.2.1, t.val.2.2.2.2), t.property⟩⟩
      invFun := fun s => ⟨(s.1, s.2.val.1, s.2.val.2.1, s.2.val.2.2.1, s.2.val.2.2.2), s.2.property⟩
      left_inv := by rintro ⟨⟨a, b, c, e, d⟩, hP⟩; rfl
      right_inv := by rintro ⟨a, ⟨⟨b, c, e, d⟩, hP⟩⟩; rfl }
  have c0 : Fintype.card (F 0) = 10 := by
    dsimp only [F, Q]
    decide
  have c1 : Fintype.card (F 1) = 10 := by
    dsimp only [F, Q]
    decide
  have c2 : Fintype.card (F 2) = 10 := by
    dsimp only [F, Q]
    decide
  have hall : ∀ i : Fin 3, Fintype.card (F i) = 10 := by
    intro i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
  rw [Nat.card_congr hEquiv, Nat.card_eq_fintype_card, Fintype.card_congr eSig]
  rw [Fintype.card_sigma]
  simp [hall]

/-- Three-color Boolean evaluator gives `1` at the witness probe for every order. -/
theorem dechter_bool3_probe_one :
    ∀ order : Fin 5 ≃ Fin 5,
      bucketElim order
        (cspFactors (R := BoolSemiring) dechterCSP3 dechterFam3) dechterAssign3 = 1 := by
  have hmarg : fullMarginal (cspFactors (R := BoolSemiring) dechterCSP3 dechterFam3) = 1 :=
    (bool_fullMarginal_eq_one_iff dechterCSP3 dechterFam3).mpr ⟨dechterWitness3, dechter_witness3_isSolution⟩
  intro order
  rw [bucketElim_eq_fullMarginal_csp]
  exact hmarg

/-- The satisfiable three-color network has evaluator one at every order and every dependent probe, including padding which does not solve the CSP. -/
theorem dechter_bool3_all_orders_probes :
    ∀ (order : Fin 5 ≃ Fin 5) (y : ∀ v, Dom dechterFam3 v),
      bucketElim order (cspFactors (R := BoolSemiring) dechterCSP3 dechterFam3) y = 1 := by
  have hmarg : fullMarginal (cspFactors (R := BoolSemiring) dechterCSP3 dechterFam3) = 1 :=
    (bool_fullMarginal_eq_one_iff dechterCSP3 dechterFam3).mpr ⟨dechterWitness3, dechter_witness3_isSolution⟩
  intro order y
  rw [bucketElim_eq_fullMarginal_csp]
  exact hmarg

/-- Two-color inequality tree on `0–1` and `0–2`. -/
def treeCSP : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 3) (Fin 2) where
  arcs := [(0, 1), (1, 0), (0, 2), (2, 0)]
  allowed _ _ a b := decide (a ≠ b)

/-- Tree domain family. -/
def treeFam : Fin 3 → Finset (Fin 2) := fun _ => {0, 1}

/-- Tree solutions are exactly `(0,1,1)` and `(1,0,0)`. -/
theorem tree_solutions_exact :
    ∀ σ : Fin 3 → Fin 2,
      Cslib.Algorithms.Lean.ArcConsistency.IsSolution treeCSP treeFam σ ↔
        ((σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 0)) := by
  intro σ
  constructor
  · intro h
    have h01 : treeCSP.allowed 0 1 (σ 0) (σ 1) = true := h.2 (0, 1) (by decide)
    have h02 : treeCSP.allowed 0 2 (σ 0) (σ 2) = true := h.2 (0, 2) (by decide)
    simp only [treeCSP] at h01 h02
    have n01 : σ 0 ≠ σ 1 := of_decide_eq_true h01
    have n02 : σ 0 ≠ σ 2 := of_decide_eq_true h02
    have hall : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
    have h0 : σ 0 = 0 ∨ σ 0 = 1 := hall (σ 0)
    have h1 : σ 1 = 0 ∨ σ 1 = 1 := hall (σ 1)
    have h2 : σ 2 = 0 ∨ σ 2 = 1 := hall (σ 2)
    rcases h0 with r0 | r0 <;> rcases h1 with r1 | r1 <;> rcases h2 with r2 | r2 <;> simp_all
  · rintro (⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩)
    · refine ⟨?_, ?_⟩
      · intro v
        fin_cases v <;> simp_all [treeFam]
      · intro e he
        simp only [treeCSP, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp_all [treeCSP]
    · refine ⟨?_, ?_⟩
      · intro v
        fin_cases v <;> simp_all [treeFam]
      · intro e he
        simp only [treeCSP, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp_all [treeCSP]

/-- Tree natural full marginal equals `2`. -/
theorem tree_nat_two :
    fullMarginal (cspFactors (R := ℕ) treeCSP treeFam) = 2 := by
  rw [nat_fullMarginal_eq_card_solutions]
  let s0 : (∀ v, Dom treeFam v) := fun v => match v with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩
  let s1 : (∀ v, Dom treeFam v) := fun v => match v with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩
  have hs0_0 : (s0 0).val = 0 := rfl
  have hs0_1 : (s0 1).val = 1 := rfl
  have hs0_2 : (s0 2).val = 1 := rfl
  have hs1_0 : (s1 0).val = 1 := rfl
  have hs1_1 : (s1 1).val = 0 := rfl
  have hs1_2 : (s1 2).val = 0 := rfl
  have m0 : Cslib.Algorithms.Lean.ArcConsistency.IsSolution treeCSP treeFam (fun v => (s0 v).val) := by
    have h := (tree_solutions_exact (fun v => (s0 v).val)).mpr (Or.inl ⟨hs0_0, hs0_1, hs0_2⟩)
    exact h
  have m1 : Cslib.Algorithms.Lean.ArcConsistency.IsSolution treeCSP treeFam (fun v => (s1 v).val) := by
    have h := (tree_solutions_exact (fun v => (s1 v).val)).mpr (Or.inr ⟨hs1_0, hs1_1, hs1_2⟩)
    exact h
  have hall : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  have hEquiv : {x : (∀ v, Dom treeFam v) // Cslib.Algorithms.Lean.ArcConsistency.IsSolution treeCSP treeFam (fun v => (x v).val)} ≃ Fin 2 :=
    { toFun := fun x => (x.val 0).val
      invFun := fun a => if a = 0 then ⟨s0, m0⟩ else ⟨s1, m1⟩
      left_inv := by
        rintro ⟨x, hx⟩
        have hs := (tree_solutions_exact (fun v => (x v).val)).mp hx
        by_cases ha : (x 0).val = 0
        · simp only [ha, reduceIte]
          rcases hs with ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩
          · apply Subtype.ext
            funext v
            fin_cases v <;> simp_all [s0, Subtype.ext_iff]
          · simp_all
        · simp only [if_neg ha]
          rcases hs with ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩
          · simp_all
          · apply Subtype.ext
            funext v
            fin_cases v <;> simp_all [s1, Subtype.ext_iff]
      right_inv := by
        intro a
        have ha : a = 0 ∨ a = 1 := hall a
        rcases ha with rfl | rfl
        · simp only [if_pos rfl, ite_true, hs0_0]
        · have h10 : ¬ (1 : Fin 2) = 0 := by decide
          simp only [if_neg h10, hs1_0] }
  rw [Nat.card_congr hEquiv]
  simp

/-- Tree Boolean decision equals `1`. -/
theorem tree_bool_one :
    fullMarginal (cspFactors (R := BoolSemiring) treeCSP treeFam) = 1 := by
  have hcast := fullMarginal_eq_card_solutions_cast (R := BoolSemiring) treeCSP treeFam
  have hcard : Nat.card {x : (∀ v, Dom treeFam v) // Cslib.Algorithms.Lean.ArcConsistency.IsSolution treeCSP treeFam (fun v => (x v).val)} = 2 := by
    rw [← nat_fullMarginal_eq_card_solutions]
    exact tree_nat_two
  rw [hcast, hcard]
  rfl

/-- Tree OR/AND evaluator gives one at every total dependent padding probe for every order. -/
theorem tree_orand_all_orders_probes :
    ∀ (order : Fin 3 ≃ Fin 3) (y : ∀ v, Dom treeFam v),
      bucketElim order (cspFactors (R := BoolSemiring) treeCSP treeFam) y = 1 := by
  intro order y
  rw [bucketElim_eq_fullMarginal_csp]
  exact tree_bool_one

/-- The original tree is satisfiable with exactly two solutions: in ordinary `Bool` with XOR addition the full marginal and the evaluated elimination are zero by even parity at every supplied order and dependent assignment, while the actual OR/AND decision is one. -/
theorem tree_xor_ring_zero :
    fullMarginal (cspFactors (R := Bool) treeCSP treeFam) = 0 ∧
      ∀ (order : Fin 3 ≃ Fin 3) (y : ∀ v, Dom treeFam v),
        bucketElim order (cspFactors (R := Bool) treeCSP treeFam) y = 0 := by
  have h0 : fullMarginal (cspFactors (R := Bool) treeCSP treeFam) = 0 := by
    have hcast := fullMarginal_eq_card_solutions_cast (R := Bool) treeCSP treeFam
    have hcard : Nat.card {x : (∀ v, Dom treeFam v) // Cslib.Algorithms.Lean.ArcConsistency.IsSolution treeCSP treeFam (fun v => (x v).val)} = 2 := by
      rw [← nat_fullMarginal_eq_card_solutions]
      exact tree_nat_two
    rw [hcast, hcard]
    decide
  exact ⟨h0, fun order y => by rw [bucketElim_eq_fullMarginal_csp, h0]⟩

/-- Permitted-arc evaluation of the real compiled factor at an explicit subtype assignment. -/
theorem tree_permitted_eval :
    ∃ x : (v : Fin 3) → ↥(treeFam v),
      (arcFactor (R := BoolSemiring) treeCSP treeFam (0, 1)).fn x = 1 ∧
        treeCSP.allowed 0 1 (x 0).val (x 1).val = true := by
  refine ⟨fun v => match v with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩, ?_, ?_⟩
  · simp [arcFactor, treeCSP]
  · simp [treeCSP]

/-- Forbidden-arc evaluation of the real compiled factor at an explicit subtype assignment. -/
theorem tree_forbidden_eval :
    ∃ x : (v : Fin 3) → ↥(treeFam v),
      (arcFactor (R := BoolSemiring) treeCSP treeFam (0, 1)).fn x = 0 ∧
        treeCSP.allowed 0 1 (x 0).val (x 1).val = false := by
  refine ⟨fun v => match v with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩, ?_, ?_⟩
  · simp [arcFactor, treeCSP]
  · simp [treeCSP]

/-- Tree factor list length and scope check. -/
theorem tree_factor_scope :
    (cspFactors (R := BoolSemiring) treeCSP treeFam).length = 4 ∧
      ∀ f ∈ cspFactors (R := BoolSemiring) treeCSP treeFam, f.scope.card ≤ 2 := by
  constructor
  · simp [cspFactors, treeCSP]
  · intro f hf
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf
    obtain ⟨a, b⟩ := e
    rw [arcFactor_scope]
    fin_cases a <;> fin_cases b <;> decide

/-- Tree witness `(0,1,1)` is a solution. -/
theorem tree_witness_sat :
    Cslib.Algorithms.Lean.ArcConsistency.IsSolution treeCSP treeFam (fun v => match v with
      | 0 => 0
      | 1 => 1
      | 2 => 1) := by
  unfold Cslib.Algorithms.Lean.ArcConsistency.IsSolution
  decide

/-- Empty domain gives marginal `0` and no solution. -/
theorem tree_empty_domain :
    fullMarginal (cspFactors (R := BoolSemiring) treeCSP (fun _ => (∅ : Finset (Fin 2)))) = 0 ∧
      ¬ ∃ σ : Fin 3 → Fin 2,
        Cslib.Algorithms.Lean.ArcConsistency.IsSolution treeCSP (fun _ => (∅ : Finset (Fin 2))) σ := by
  constructor
  · exact fullMarginal_zero_of_empty_domain treeCSP _ 0 rfl
  · rintro ⟨σ, hs⟩
    rcases hs with ⟨hmem, -⟩
    simpa using hmem 0

/-- Isolated one-variable two-value network counts `2`. -/
def isoCSP : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 1) (Fin 2) where
  arcs := []
  allowed _ _ _ _ := true

theorem iso_count_two :
    fullMarginal (cspFactors (R := ℕ) isoCSP (fun _ => ({0, 1} : Finset (Fin 2)))) = 2 := by
  decide

/-- Isolated witness is a solution. -/
theorem iso_witness_sat :
    Cslib.Algorithms.Lean.ArcConsistency.IsSolution isoCSP (fun _ => ({0, 1} : Finset (Fin 2)))
      (fun _ => 0) := by
  unfold Cslib.Algorithms.Lean.ArcConsistency.IsSolution
  decide

/-- Self-arc allowing only value `0` counts `1`. -/
def selfOnlyCSP : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 1) (Fin 2) where
  arcs := [(0, 0)]
  allowed _ _ a b := decide (a = 0 ∧ b = 0)

/-- Self-loop: value `0` is an explicit solution whereas `1` is not. -/
theorem self_loop_zero_vs_one :
    Cslib.Algorithms.Lean.ArcConsistency.IsSolution selfOnlyCSP
        (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 0) ∧
      ¬ Cslib.Algorithms.Lean.ArcConsistency.IsSolution selfOnlyCSP
        (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 1) := by
  unfold Cslib.Algorithms.Lean.ArcConsistency.IsSolution
  decide

theorem self_only_count_one :
    fullMarginal (cspFactors (R := ℕ) selfOnlyCSP (fun _ => ({0, 1} : Finset (Fin 2)))) = 1 := by
  decide

/-- Asymmetric listed arc with no allowed pair gives zero. -/
def asymCSP : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 2) (Fin 2) where
  arcs := [(0, 1)]
  allowed _ _ _ _ := false

theorem asym_count_zero :
    fullMarginal (cspFactors (R := ℕ) asymCSP (fun _ => ({0, 1} : Finset (Fin 2)))) = 0 := by
  decide

/-- Four-variable inequality star: centre `0` with leaves `1, 2, 3`. -/
def starCSP : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 4) (Fin 4) where
  arcs := [(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0)]
  allowed _ _ a b := decide (a ≠ b)

/-- Star domains: centre `{0,1,2,3}`, leaves `{0}`, `{1}`, `{2,3}`. -/
def starFam : Fin 4 → Finset (Fin 4) :=
  fun v => match v with
  | 0 => {0, 1, 2, 3}
  | 1 => {0}
  | 2 => {1}
  | 3 => {2, 3}

/-- Star identity order. -/
def starOrder : Fin 4 ≃ Fin 4 := Equiv.refl (Fin 4)

/-- Star centre witness `(2,0,1,3)` as plain values. -/
def starWitness : Fin 4 → Fin 4 :=
  fun v => match v with
  | 0 => 2
  | 1 => 0
  | 2 => 1
  | 3 => 3

/-- Dependent star witness assignment. -/
def starAssign : (v : Fin 4) → ↥(starFam v) :=
  fun v => match v with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩

/-- Compiled star factor list. -/
noncomputable abbrev starFactors : List (Factor (fun v => ↥(starFam v)) BoolSemiring) :=
  cspFactors (R := BoolSemiring) starCSP starFam

/-- Stored bucket of a given star vertex. -/
noncomputable abbrev starBucket (v : Fin 4) : List (Factor (fun v => ↥(starFam v)) BoolSemiring) :=
  bucket starOrder starFactors v

/-- Emitted star message at a given vertex. -/
noncomputable abbrev starMsg (v : Fin 4) : Factor (fun v => ↥(starFam v)) BoolSemiring :=
  message v (bucket starOrder starFactors v)

/-- Erasure of the star witness. -/
def starWitnessVal : Fin 4 → Fin 4 :=
  fun v => (starAssign v).val

/-- Star uses both orientations per edge. -/
theorem star_both_orientations :
    (0, 1) ∈ starCSP.arcs ∧ (1, 0) ∈ starCSP.arcs ∧
      (0, 2) ∈ starCSP.arcs ∧ (2, 0) ∈ starCSP.arcs ∧
      (0, 3) ∈ starCSP.arcs ∧ (3, 0) ∈ starCSP.arcs := by
  decide

/-- Each leaf's actual outgoing message: leaf `1` passes iff centre `≠ 0`,
  leaf `2` iff centre `≠ 1`, leaf `3` is always one. -/
theorem star_leaf_messages :
    (∀ y : ∀ v, Dom starFam v, (starMsg 1).fn y = 1 ↔ (y 0).val ≠ 0) ∧
      (∀ y : ∀ v, Dom starFam v, (starMsg 2).fn y = 1 ↔ (y 0).val ≠ 1) ∧
      (∀ y : ∀ v, Dom starFam v, (starMsg 3).fn y = 1) := by
  have hbase : ∀ f ∈ starFactors, f.WellScoped :=
    fun f hf => cspFactors_wellScoped starCSP starFam f hf
  have helim : ∀ (P : List (Factor (fun v => Dom starFam v) BoolSemiring)) (v : Fin 4),
      (∀ f ∈ P, f.WellScoped) → ∀ f ∈ eliminate v P, f.WellScoped := by
    intro P v hP f hf
    simp only [eliminate, List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · exact hP f (List.mem_of_mem_filter hf)
    · exact wellScoped_message v (fun g hg => hP g (List.mem_of_mem_filter hg))
  have hpend : ∀ (l : List (Fin 4)) (P : List (Factor (fun v => Dom starFam v) BoolSemiring)),
      (∀ f ∈ P, f.WellScoped) → ∀ f ∈ l.foldl (fun P i => eliminate (starOrder.symm i) P) P, f.WellScoped := by
    intro l
    induction l with
    | nil => intro P hP f hf; exact hP f hf
    | cons i t ih => intro P hP f hf; exact ih _ (helim _ _ hP) f hf
  have hwell : ∀ (v : Fin 4) (f : Factor (fun v => Dom starFam v) BoolSemiring),
      f ∈ starBucket v → f.WellScoped := by
    intro v f hf
    have hmem : f ∈ pendingAt starOrder starFactors v := List.mem_of_mem_filter hf
    exact hpend _ _ hbase f hmem
  have hW1 : (starMsg 1).WellScoped := wellScoped_message 1 (fun f hf => hwell 1 f hf)
  have hW2 : (starMsg 2).WellScoped := wellScoped_message 2 (fun f hf => hwell 2 f hf)
  have hW3 : (starMsg 3).WellScoped := wellScoped_message 3 (fun f hf => hwell 3 f hf)
  have hS1 : (starMsg 1).scope = {0} := by rfl
  have hS2 : (starMsg 2).scope = {0} := by rfl
  have hS3 : (starMsg 3).scope = {0} := by rfl
  let hcen : ∀ a : Fin 4, a ∈ starFam 0 := fun a => by fin_cases a <;> decide
  let rep : Fin 4 → Fin 2 → ∀ v, Dom starFam v := fun a k v => match v with
    | 0 => ⟨a, hcen a⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨if k = 0 then 2 else 3, by fin_cases k <;> simp_all <;> decide⟩
  have hrep0 : ∀ (a : Fin 4) (k : Fin 2), ((rep a k 0).val = a) := fun a k => rfl
  have hcover : ∀ y : ∀ v, Dom starFam v, ∃ a : Fin 4, ∃ k : Fin 2, y = rep a k := by
    intro y
    have h1 : (y 1).val = 0 := by have h := (y 1).property; simp [starFam] at h; exact h
    have h2 : (y 2).val = 1 := by have h := (y 2).property; simp [starFam] at h; exact h
    have h3 : (y 3).val = 2 ∨ (y 3).val = 3 := by
      have h := (y 3).property; simp [starFam] at h; exact h
    refine ⟨(y 0).val, (if (y 3).val = 2 then 0 else 1), ?_⟩
    funext v
    fin_cases v
    · exact Subtype.ext rfl
    · exact Subtype.ext h1
    · exact Subtype.ext h2
    · apply Subtype.ext
      rcases h3 with h | h <;> simp [rep, h]
  have htab1 : ∀ (a : Fin 4) (k : Fin 2), ((starMsg 1).fn (rep a k) = 1 ↔ a ≠ 0) := by
    intro a k; fin_cases a <;> fin_cases k <;> simp only [rep, hcen] <;> decide
  have htab2 : ∀ (a : Fin 4) (k : Fin 2), ((starMsg 2).fn (rep a k) = 1 ↔ a ≠ 1) := by
    intro a k; fin_cases a <;> fin_cases k <;> simp only [rep, hcen] <;> decide
  have htab3 : ∀ (a : Fin 4) (k : Fin 2), ((starMsg 3).fn (rep a k) = 1) := by
    intro a k; fin_cases a <;> fin_cases k <;> simp only [rep, hcen] <;> decide
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
  · obtain ⟨a, k, rfl⟩ := hcover y
    have heq : (rep a k 0).val = a := rfl
    rw [heq]; exact htab1 a k
  · obtain ⟨a, k, rfl⟩ := hcover y
    have heq : (rep a k 0).val = a := rfl
    rw [heq]; exact htab2 a k
  · obtain ⟨a, k, rfl⟩ := hcover y
    exact htab3 a k

/-- All factors in the centre's real stored bucket are one iff centre is `2` or `3`. -/
theorem star_centre_two_or_three :
    ∀ y : ∀ v, Dom starFam v,
      (∀ f ∈ starBucket 0, f.fn y = 1) ↔ ((y 0).val = 2 ∨ (y 0).val = 3) := by
  have hC : starBucket 0 = [starMsg 3, starMsg 2, starMsg 1] := by rfl
  intro y
  rw [hC]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    have h1 := h _ (Or.inr (Or.inr rfl))
    have h2 := h _ (Or.inr (Or.inl rfl))
    have h3 := h _ (Or.inl rfl)
    rw [(star_leaf_messages).2.1 y] at h2
    rw [(star_leaf_messages).1 y] at h1
    have h01 : (y 0).val = 0 ∨ (y 0).val = 1 ∨ (y 0).val = 2 ∨ (y 0).val = 3 := by
      have h := (y 0).property; simp [starFam] at h; exact h
    rcases h01 with h0 | h0 | h0 | h0
    · exact absurd h0 h1
    · exact absurd h0 h2
    · exact Or.inl h0
    · exact Or.inr h0
  · intro h f hf
    rcases hf with rfl | rfl | rfl
    · exact (star_leaf_messages).2.2 y
    · rw [(star_leaf_messages).2.1 y]
      rcases h with h | h <;> simp [h]
    · rw [(star_leaf_messages).1 y]
      rcases h with h | h <;> simp [h]

/-- Concrete `(2,0,1,3)` satisfies every stored bucket prefix and the original constraints. -/
theorem star_witness_sat :
    PrefixSat starCSP starFam 4 starOrder starAssign 1 ∧
      PrefixSat starCSP starFam 4 starOrder starAssign 2 ∧
      PrefixSat starCSP starFam 4 starOrder starAssign 3 ∧
      PrefixSat starCSP starFam 4 starOrder starAssign 4 ∧
      Cslib.Algorithms.Lean.ArcConsistency.IsSolution starCSP starFam starWitness := by
  have hC : starBucket 0 = [starMsg 3, starMsg 2, starMsg 1] := by rfl
  have h1 : (starMsg 1).fn starAssign = 1 := by decide
  have h2 : (starMsg 2).fn starAssign = 1 := by decide
  have h3 : (starMsg 3).fn starAssign = 1 := by decide
  have h0mem : ∀ f ∈ starBucket 0, f.fn starAssign = 1 := by
    intro f hf; rw [hC] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact h3
    · exact h2
    · exact h1
  have hB1 : ∀ f ∈ starBucket 1, f.fn starAssign = 1 := by
    intro f hf
    have hS : (starMsg 1).fn starAssign = 1 := h1
    have hBl : starBucket 1 = [(arcFactor (R := BoolSemiring) starCSP starFam (0, 1)),
      (arcFactor (R := BoolSemiring) starCSP starFam (1, 0))] := by rfl
    rw [hBl] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  have hB2 : ∀ f ∈ starBucket 2, f.fn starAssign = 1 := by
    intro f hf
    have hBl : starBucket 2 = [(arcFactor (R := BoolSemiring) starCSP starFam (0, 2)),
      (arcFactor (R := BoolSemiring) starCSP starFam (2, 0))] := by rfl
    rw [hBl] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  have hB3 : ∀ f ∈ starBucket 3, f.fn starAssign = 1 := by
    intro f hf
    have hBl : starBucket 3 = [(arcFactor (R := BoolSemiring) starCSP starFam (0, 3)),
      (arcFactor (R := BoolSemiring) starCSP starFam (3, 0))] := by rfl
    rw [hBl] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw f hf
    fin_cases w <;> simp [starOrder] at hw
    · exact h0mem f hf
  · intro w hw f hf
    fin_cases w <;> simp [starOrder] at hw ⊢
    · exact h0mem f hf
    · exact hB1 f hf
  · intro w hw f hf
    fin_cases w <;> simp [starOrder] at hw ⊢
    · exact h0mem f hf
    · exact hB1 f hf
    · exact hB2 f hf
  · intro w hw f hf
    fin_cases w
    · exact h0mem f hf
    · exact hB1 f hf
    · exact hB2 f hf
    · exact hB3 f hf
  · unfold Cslib.Algorithms.Lean.ArcConsistency.IsSolution
    decide

/-- At centre `0` an earlier stored predicate fails. -/
theorem star_centre_zero_fails :
    ∃ f ∈ starBucket 0, ∀ y : ∀ v, Dom starFam v,
      (y 0).val = 0 → f.fn y = 0 := by
  have hC : starBucket 0 = [starMsg 3, starMsg 2, starMsg 1] := by rfl
  refine ⟨starMsg 1, by rw [hC]; simp, fun y hy => ?_⟩
  have h1 : (starMsg 1).fn y ≠ 1 := fun hc => (((star_leaf_messages).1 y).mp hc) hy
  cases hb : (starMsg 1).fn y with
  | mk v =>
    cases v with
    | false => rfl
    | true => exact absurd hb h1

/-- At centre `0` no leaf-`1` update can satisfy the leaf-`1` message. -/
theorem star_no_leaf1_update :
    (∀ y : ∀ v, Dom starFam v, (y 0).val = 0 → (starMsg 1).fn y = 0) ∧
      (∀ y : ∀ v, Dom starFam v, (y 0).val = 0 →
        ∀ c : ↥(starFam 1), ∃ f ∈ starBucket 1, f.fn (Function.update y 1 c) = 0) := by
  have hBl : starBucket 1 = [(arcFactor (R := BoolSemiring) starCSP starFam (0, 1)),
      (arcFactor (R := BoolSemiring) starCSP starFam (1, 0))] := by rfl
  have hfirst : ∀ y : ∀ v, Dom starFam v, (y 0).val = 0 → (starMsg 1).fn y = 0 := by
    intro y hy
    have h1 : (starMsg 1).fn y ≠ 1 := fun hc => (((star_leaf_messages).1 y).mp hc) hy
    cases hb : (starMsg 1).fn y with
    | mk v =>
      cases v with
      | false => rfl
      | true => exact absurd hb h1
  refine ⟨hfirst, fun y hy c => ?_⟩
  have hc0 : c.val = 0 := by have h := c.property; simp [starFam] at h; exact h
  refine ⟨arcFactor (R := BoolSemiring) starCSP starFam (0, 1), by rw [hBl]; simp, ?_⟩
  have hfn : (arcFactor (R := BoolSemiring) starCSP starFam (0, 1)).fn (Function.update y 1 c) = 0 := by
    simp [arcFactor, starCSP, hy, hc0]
  exact hfn

/-- The original network is not `BacktrackFree` in identity order: centre `0` alone is an
  original partial solution but leaf `1` (`{0}`) cannot extend it. -/
theorem star_not_backtrackfree :
    ¬ Cslib.Algorithms.Lean.ArcConsistency.BacktrackFree starCSP starFam starOrder := by
  intro hbf
  have hord : ∀ x : Fin 4, (starOrder x).val = x.val := fun x => rfl
  let tau : Fin 4 → Option (Fin 4) := fun x => if x = 0 then some 0 else none
  have hscope : ∀ x, (tau x).isSome ↔ starOrder x < starOrder 1 := by
    intro x
    fin_cases x <;> simp [tau, starOrder]
  have hpart : Cslib.Algorithms.Lean.ArcConsistency.IsPartialSolution starCSP starFam tau := by
    constructor
    · intro x a ha
      fin_cases x <;> simp [tau, starFam] at ha ⊢ <;> simp_all
    · intro e he a ha b hb
      simp [starCSP] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tau] at ha hb ⊢
  obtain ⟨b, hbmem, hbpart⟩ := hbf 1 tau hscope hpart
  have hb0 : b = 0 := by have h := hbmem; simp [starFam] at h; exact h
  subst hb0
  have hcon := hbpart.2 (0, 1) (by decide) 0 (by simp [tau, Function.update]) 0 (by simp [tau, Function.update])
  simp [starCSP, Function.update] at hcon

/-- Four-vertex four-color path on `0–1–2–3` with both directed arcs per edge. -/
def pathCSP : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP (Fin 4) (Fin 4) where
  arcs := [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)]
  allowed _ _ a b := decide (a ≠ b)

/-- Path domain family. -/
def pathFam : Fin 4 → Finset (Fin 4) := fun _ => {0, 1, 2, 3}

/-- Path identity order. -/
def pathOrder : Fin 4 ≃ Fin 4 := Equiv.refl (Fin 4)

/-- Path probe assignment. -/
def pathAssign : (v : Fin 4) → ↥(pathFam v) :=
  fun v => match v with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨1, by decide⟩

/-- Path erasure. -/
def pathVal : Fin 4 → Fin 4 :=
  fun v => (pathAssign v).val

/-- Six directed arcs. -/
theorem path_arcs_six :
    pathCSP.arcs.length = 6 := by
  decide

/-- Undirected constraint graph is `pathGraph 4` with induced width `1`. -/
theorem path_width_one :
    Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP.constraintGraph pathCSP =
      SimpleGraph.pathGraph 4 ∧
      SimpleGraph.inducedWidth pathOrder
        (Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP.constraintGraph pathCSP) = 1 := by
  have heq : Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP.constraintGraph pathCSP = SimpleGraph.pathGraph 4 := by
    ext x y
    fin_cases x <;> fin_cases y <;> decide
  refine ⟨heq, ?_⟩
  rw [heq]
  first
    | exact inducedWidth_pathGraph (by decide)
    | exact SimpleGraph.inducedWidth_pathGraph (by decide)

/-- Compiled runtime on the six path factors respects the `234` bound. -/
theorem path_time_le_bound :
    (bucketElimM pathOrder (cspFactors (R := BoolSemiring) pathCSP pathFam) pathAssign).time ≤ 234 := by
  have hk : ∀ v, Fintype.card (Dom pathFam v) ≤ 4 := by
    intro v
    fin_cases v <;> decide
  have hw : SimpleGraph.inducedWidth pathOrder (Cslib.Algorithms.Lean.ArcConsistency.BinaryCSP.constraintGraph pathCSP) = 1 := by
    exact (path_width_one).2
  have h := bucketElimM_time_csp pathCSP pathFam 4 pathOrder pathAssign hk
  rw [hw] at h
  simpa [pathCSP] using h

/-- Actual native `bucketElimM` time is `119` on the real compiled path. -/
theorem path_time_eq :
    (bucketElimM pathOrder (cspFactors (R := BoolSemiring) pathCSP pathFam) pathAssign).time = 119 := by
  rw [bucketElimM_time]
  decide

/-- Path witness satisfies every arc and is a solution. -/
theorem path_witness_sat :
    (∀ e ∈ pathCSP.arcs, pathCSP.allowed e.1 e.2 (pathVal e.1) (pathVal e.2) = true) ∧
      Cslib.Algorithms.Lean.ArcConsistency.IsSolution pathCSP pathFam pathVal := by
  unfold Cslib.Algorithms.Lean.ArcConsistency.IsSolution
  decide

/-- Every compiled path factor has scope of size two. -/
theorem path_scope_decision :
    ∀ f ∈ cspFactors (R := BoolSemiring) pathCSP pathFam, f.scope.card = 2 := by
  intro f hf
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
  rw [arcFactor_scope]
  simp [pathCSP] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

end Cslib.MachineLearning.GraphicalModels.BucketEliminationCSPTests
