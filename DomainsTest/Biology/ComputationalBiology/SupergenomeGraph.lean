/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SupergenomeGraph

/-!
# Supergenome graph examples and counterexamples

The two colors of the first alignment read the same three blocks in opposite orders.
The other examples isolate positional overlap and repetition of a block label, respectively.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.ComputationalBiology.SupergenomeGraph

open Cslib.Bioinformatics.Alignment.Supergenome
open Domains.Biology.ComputationalBiology.SupergenomeGraph

private abbrev unitRows {n m k : ℕ} (len : Fin k → ℕ) (label : Fin m → Fin n)
    (ctg : Fin m → Fin k) (start : Fin m → ℕ) (bd : ∀ r, start r < len (ctg r)) :
    Assembly (fun _ : Fin n ↦ 1) where
  contigs := k
  length := len
  rows := m
  block := label
  contig := ctg
  start := start
  reverse _ := false
  occupied _ := {0}
  nonempty _ := Finset.singleton_nonempty _
  bounded r := by
    simpa only [Finset.card_singleton] using Nat.succ_le_of_lt (bd r)

private instance {n : ℕ} {w : Fin n → ℕ} (A : Assembly w) (r c p) : Decidable (A.Covers r c p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private instance {n : ℕ} {w : Fin n → ℕ} (A : Assembly w) (r s) : Decidable (A.Before r s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private instance {n : ℕ} {w : Fin n → ℕ} (A : Assembly w) (r s) : Decidable (A.Precedes r s) :=
  inferInstanceAs (Decidable (A.Before r s ∧ ¬ ∃ t, A.Before r t ∧ A.Before t s))

private instance {n : ℕ} {w : Fin n → ℕ} (A : Assembly w) (b d) : Decidable (A.Edge b d) :=
  inferInstanceAs (Decidable (∃ r s, A.block r = b ∧ A.block s = d ∧ A.Precedes r s))

private theorem irredundantOfBounded {n : ℕ} {w : Fin n → ℕ} (A : Assembly w)
    (h : ∀ r s c (p : Fin (A.length c)), A.Covers r c p → A.Covers s c p →
      A.block r = A.block s) : A.Irredundant := by
  intro r s c p hr hs
  have bd := A.bounded r
  rw [hr.1] at bd
  exact h r s c ⟨p,hr.2.2.trans_le bd⟩ hr hs

private abbrev good (rev : Bool) : Assembly (fun _ : Fin 4 ↦ 1) :=
  unitRows (k := 3) (fun c ↦ if c = 0 then 3 else if c = 1 then 1 else 0) id
    (fun r ↦ if r = 3 then 1 else 0)
    (fun r ↦ if r = 3 then 0 else if rev then 2 - r.val else r.val)
    (by cases rev <;> decide)

private abbrev alignment : MultipleAlignment 2 4 where
  width _ := 1
  assembly G := good (G != 0)
  represented b := ⟨0,b,rfl⟩

private theorem valid (rev : Bool) : (good rev).Valid := by
  refine ⟨?_, irredundantOfBounded _ ?_, Function.injective_id⟩
  · unfold Assembly.Complete
    cases rev <;> decide +kernel
  · cases rev <;> decide +kernel

example : alignment.IsSupergenome := fun G ↦ valid (G != 0)

-- In the first color, 0 → 1 → 2; in the other, 2 → 1 → 0. No shortcuts or cross-contig edges.
example : ∀ (rev : Bool) b d, (good rev).Edge b d ↔ (b,d) ∈
    (if rev then [(2,1),(1,0)] else [(0,1),(1,2)] : List (Fin 4 × Fin 4)) := by decide +kernel

example : RespectsBetweenness alignment (Equiv.refl (Fin 4)) := by
  unfold RespectsBetweenness
  decide +kernel

example : ¬ RespectsBetweenness alignment (Equiv.swap 0 1) := by
  unfold RespectsBetweenness
  decide +kernel

-- The isolated block still contributes one vertex; the length-zero contig contributes none.
example : ∀ (rev : Bool) (c : Fin 3), ((good rev).starts c).card =
    (if c = 0 then 3 else if c = 1 then 1 else 0) := by decide +kernel

example : BlockBefore (good false) 0 1 ∧ BlockBefore (good false) 1 2 := by
  exact ⟨⟨0,rfl,1,rfl,by decide⟩, ⟨1,rfl,2,rfl,by decide⟩⟩

example : ¬ Relation.TransGen (good true).Edge 1 1 := colorAcyclic _ (valid true).oneRow 1

-- Without irredundancy: two distinct blocks cover base 0 and both point to block 2 at base 1.
private abbrev overlap : Assembly (fun _ : Fin 3 ↦ 1) :=
  unitRows (k := 1) (fun _ ↦ 2) id (fun _ ↦ 0) (fun r ↦ if r = 2 then 1 else 0) (by decide)

example : overlap.Complete ∧ Function.Injective overlap.block ∧ ¬ overlap.Irredundant ∧
    (⟨0,0⟩ : overlap.Position) ∈ support overlap 0 ∧
    (⟨0,0⟩ : overlap.Position) ∈ support overlap 1 ∧ overlap.Edge 0 2 ∧ overlap.Edge 1 2 := by
  refine ⟨?_, Function.injective_id, ?_, ⟨0,rfl,by decide⟩, ⟨1,rfl,by decide⟩, by decide⟩
  · unfold Assembly.Complete
    decide +kernel
  · intro h
    exact (by decide : (0 : Fin 3) ≠ 1) (h 0 1 0 0 (by decide) (by decide))

-- Without injectivity: the physical word 0,1,0,2 has disjoint bases and covers the contig,
-- but creates the cycle 0 → 1 → 0 as well as a second successor 2 of block 0.
private abbrev repeated : Assembly (fun _ : Fin 3 ↦ 1) :=
  unitRows (m := 4) (k := 1) (fun _ ↦ 4) (fun r ↦ if r = 1 then 1 else if r = 3 then 2 else 0)
    (fun _ ↦ 0) Fin.val (by decide)

example : repeated.Complete ∧ repeated.Irredundant ∧ ¬ Function.Injective repeated.block ∧
    repeated.Edge 0 1 ∧ repeated.Edge 0 2 ∧ Relation.TransGen repeated.Edge 0 0 := by
  refine ⟨?_, irredundantOfBounded _ (by decide +kernel), ?_, by decide, by decide,
    (Relation.TransGen.single (b := (1 : Fin 3)) (by decide)).tail (by decide)⟩
  · unfold Assembly.Complete
    decide +kernel
  · intro h
    exact (by decide : (0 : Fin 4) ≠ 2) (h (a₁ := 0) (a₂ := 2) rfl)

end DomainsTest.Biology.ComputationalBiology.SupergenomeGraph
