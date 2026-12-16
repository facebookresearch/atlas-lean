/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCostPortSpec
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryTerms
import Mathlib.Tactic.FinCases

/-!
# Preparing the vertex and three local edge bases at a junction

The formulas read five generated counts: the two ring offsets, the ring size, the current
position, and its cyclic predecessor. Each of the four output counts is a fixed affine
combination. These are actual stack writes, not size bounds for pure labels.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

-- Coefficients of vertex, incoming, outgoing and terminal bases, in destination order.
def costGeometryCoefficients (d : Fin 4) : List (Fin 5 × ℕ) :=
  match d.val with
  | 0 => [(0, 1), (3, 1)]
  | 1 => [(1, 1), (4, 3)]
  | 2 => [(1, 1), (3, 3)]
  | _ => [(1, 1), (2, 3), (3, 2)]

-- The original five operands occupy consecutive slots 12–16.
def costOperandRegister (i : Fin 5) : Fin 17 := ⟨i.val + 12, by have := i.isLt; omega⟩

-- Place the generated labels in registers 0–3 of the local cost writer.
def costFieldRegister (d : Fin 4) : Fin 17 := Fin.castLE (by decide) d

-- The arithmetic specification, using the numbering formulas already checked against the graph.
def costGeometryValue (g : Fin 5 → ℕ) (d : Fin 4) : ℕ :=
  match d.val with
  | 0 => g 0 + g 3
  | 1 => g 1 + 3 * g 4
  | 2 => g 1 + 3 * g 3
  | _ => g 1 + 3 * g 2 + 2 * g 3

-- The same finite coefficients applied to the concrete word registers.
def costGeometryTerms (l : Fin 17 ↪ K) (d : Fin 4) :
    List (UnaryTerm (l (costFieldRegister d)) (l 7)) :=
  (costGeometryCoefficients d).map fun (i, c) =>
    (⟨l (costOperandRegister i), by
      have h : ∀ i : Fin 5, ∀ d : Fin 4, costOperandRegister i ≠ costFieldRegister d := by decide
      exact fun e => h i d (l.injective e), by
      have h : ∀ i : Fin 5, costOperandRegister i ≠ 7 := by decide
      exact fun e => h i (l.injective e)⟩, c)

-- Load a single output field, leaving the other fields and caller stacks unchanged.
noncomputable def loadCostGeometryField (l : Fin 17 ↪ K) (d : Fin 4) : Program K Unit :=
  addUnaryTerms (l (costFieldRegister d)) (l 7) (costGeometryTerms l d)

-- A uniform linear bound holds for all four finite choices of field.
theorem loadCostGeometryField_run (l : Fin 17 ↪ K) (S : Store K) (g : Fin 5 → ℕ) (d : Fin 4)
    (N : ℕ) (hN : ∀ i, g i ≤ N) (hG : ∀ i, S (l (costOperandRegister i)) = cnt true (g i))
    (hD : S (l (costFieldRegister d)) = []) (hW : S (l 7) = []) :
    Works (loadCostGeometryField l d) (12 * N + 16) S
      (some ((), update S (l (costFieldRegister d)) (cnt true (costGeometryValue g d)))) := by
  have hne : ∀ d : Fin 4, costFieldRegister d ≠ 7 := by decide
  have hSrc : ∀ p ∈ costGeometryTerms l d, S p.1.val = cnt true (S p.1.val).length := by
    intro p hp
    obtain ⟨⟨i, c⟩, _, rfl⟩ := List.mem_map.mp hp
    simp [hG i, cnt]
  have hS (i : Fin 5) : (S (l (costOperandRegister i))).length = g i := by simp [hG i, cnt]
  have hRun := addUnaryTerms_run (l (costFieldRegister d)) (l 7)
    (fun e => hne d (l.injective e)) S (costGeometryTerms l d) 0 hD hW hSrc
  have hVal : unaryTermSum S (costGeometryTerms l d) = costGeometryValue g d := by
    fin_cases d <;> simp [unaryTermSum, costGeometryTerms, costGeometryCoefficients,
      costGeometryValue, hS, Nat.add_assoc]
  have hTime : unaryTermBound S (costGeometryTerms l d) ≤ 12 * N + 16 := by
    have h0 := hN 0
    have h1 := hN 1
    have h2 := hN 2
    have h3 := hN 3
    have h4 := hN 4
    fin_cases d <;> simp [unaryTermBound, costGeometryTerms, costGeometryCoefficients, hS] <;> omega
  rw [hVal, Nat.zero_add] at hRun
  exact hRun.mono hTime

-- Load a fixed sequence of distinct destinations.
noncomputable def loadCostGeometryFields (l : Fin 17 ↪ K) : List (Fin 4) → Program K Unit
  | [] => pure ()
  | d :: ds => bind (loadCostGeometryField l d) (fun _ => loadCostGeometryFields l ds)

-- The exact effect of loading a sequence of affine fields.
def costGeometryStore (l : Fin 17 ↪ K) (g : Fin 5 → ℕ) (S : Store K) : List (Fin 4) → Store K
  | [] => S
  | d :: ds => costGeometryStore l g (update S (l (costFieldRegister d))
      (cnt true (costGeometryValue g d))) ds

-- All four destinations can be reused when looping over junctions.
theorem loadCostGeometryFields_run (l : Fin 17 ↪ K) (S : Store K) (g : Fin 5 → ℕ)
    (ds : List (Fin 4)) (N : ℕ) (hN : ∀ i, g i ≤ N)
    (hG : ∀ i, S (l (costOperandRegister i)) = cnt true (g i))
    (hD : ∀ d ∈ ds, S (l (costFieldRegister d)) = []) (hW : S (l 7) = []) (hn : ds.Nodup) :
    Works (loadCostGeometryFields l ds) (ds.length * (12 * N + 16) + 1) S
      (some ((), costGeometryStore l g S ds)) := by
  induction ds generalizing S with
  | nil =>
    simpa only [loadCostGeometryFields, costGeometryStore, List.length_nil, Nat.zero_mul,
      Nat.zero_add] using pure_run () S
  | cons d ds ih =>
    let T := update S (l (costFieldRegister d)) (cnt true (costGeometryValue g d))
    have hRun := loadCostGeometryField_run l S g d N hN hG (hD d List.mem_cons_self) hW
    have hb : ∀ i : Fin 5, ∀ d : Fin 4, costOperandRegister i ≠ costFieldRegister d := by decide
    have hw : ∀ d : Fin 4, (7 : Fin 17) ≠ costFieldRegister d := by decide
    have hT (i : Fin 5) : T (l (costOperandRegister i)) = cnt true (g i) :=
      (update_of_ne (fun e => hb i d (l.injective e)) _ _).trans (hG i)
    have hEmpty (k : Fin 4) (hk : k ∈ ds) : T (l (costFieldRegister k)) = [] := by
      have hne : k ≠ d := fun e => (List.nodup_cons.mp hn).1 (e ▸ hk)
      have he : l (costFieldRegister k) ≠ l (costFieldRegister d) := fun e =>
        hne (Fin.ext (congrArg (fun i : Fin 17 => i.val) (l.injective e)))
      exact (update_of_ne he _ _).trans (hD k (List.mem_cons_of_mem _ hk))
    have hTail := ih T hT hEmpty ((update_of_ne (fun e => hw d (l.injective e)) _ _).trans hW)
      (List.nodup_cons.mp hn).2
    have h := bind_some (q := fun _ => loadCostGeometryFields l ds) hRun hTail
    refine h.mono ?_
    simp only [List.length_cons, Nat.succ_mul]
    omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
