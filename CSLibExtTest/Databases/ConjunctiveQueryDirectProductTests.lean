/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryDirectProduct

/-! # Tests for conjunctive queries on direct product databases -/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueryDirectProductTests

open Cslib.Databases.ConjunctiveQueries

private def chain : CQ := ⟨[0, 2], [(0, [0, 1]), (1, [1, 2])]⟩

private def leftDB : DB
  | 0 => {[7, 8]}
  | 1 => {[8, 9]}
  | _ => ∅

private def rightDB : DB
  | 0 => {[11, 12]}
  | 1 => {[12, 13]}
  | _ => ∅

private def brokenRightDB : DB
  | 0 => {[11, 12]}
  | 1 => {[99, 13]}
  | _ => ∅

private def leftAssign : Assign := fun v => v + 7
private def rightAssign : Assign := fun v => v + 11

example (pair : (ℕ × ℕ) ≃ ℕ) (D E : DB) (q : CQ) (σ τ : Assign) :
    Satisfies (dbDirectProduct pair D E) q (fun v => pair (σ v, τ v)) ↔
      Satisfies D q σ ∧ Satisfies E q τ :=
  satisfies_dbDirectProduct_iff pair D E q σ τ

example (pair : (ℕ × ℕ) ≃ ℕ) :
    Satisfies (dbDirectProduct pair leftDB rightDB) chain
      (fun v => pair (leftAssign v, rightAssign v)) := by
  apply (satisfies_dbDirectProduct_iff pair leftDB rightDB chain leftAssign rightAssign).mpr
  constructor <;> intro a ha <;> simp [chain] at ha <;> rcases ha with rfl | rfl <;> decide

example (pair : (ℕ × ℕ) ≃ ℕ) :
    ¬ Satisfies (dbDirectProduct pair leftDB brokenRightDB) chain
      (fun v => pair (leftAssign v, rightAssign v)) := by
  intro h
  have hbad :=
    (satisfies_dbDirectProduct_iff pair leftDB brokenRightDB chain leftAssign rightAssign).mp h
  have hm := hbad.2 (1, [1, 2]) (by simp [chain])
  change [12, 13] ∈ ({[99, 13]} : Finset (List ℕ)) at hm
  exact (by decide : [12, 13] ∉ ({[99, 13]} : Finset (List ℕ))) hm

-- Without the length test, zipping these two stored tuples would produce this unary tuple.
example (pair : (ℕ × ℕ) ≃ ℕ) :
    [pair (7, 11)] ∉ dbDirectProduct pair (fun _ => {[7]}) (fun _ => {[11, 13]}) 0 := by
  intro h
  unfold dbDirectProduct at h
  obtain ⟨p, hp, _⟩ := Finset.mem_image.mp h
  obtain ⟨hp, hlen⟩ := Finset.mem_filter.mp hp
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
  have hx' : p.1 = [7] := Finset.mem_singleton.mp hx
  have hy' : p.2 = [11, 13] := Finset.mem_singleton.mp hy
  rw [hx', hy'] at hlen
  simp at hlen

end Cslib.Databases.ConjunctiveQueryDirectProductTests
