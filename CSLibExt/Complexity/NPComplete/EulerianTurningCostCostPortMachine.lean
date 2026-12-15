/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCostPortSpec
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryArithmetic

/-!
# Loading a fixed port's global edge number

The three group bases are read-only generated counts. Copy the selected base and add the
port's constant increment. This calculation neither scans raw SAT names nor identifies
parallel edges with the same pair of endpoints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

-- Registers 1–3 are the incoming rail, outgoing rail and terminal groups.
def costBaseRegister (r : Fin 3) : Fin 12 := ⟨r.val + 1, by have := r.isLt; omega⟩

-- Separate destinations keep the two global edge identities available.
def costPortRegister (right : Bool) : Fin 12 := if right then 6 else 5

-- Only the selected destination changes.
noncomputable def loadCostPort (l : Fin 12 ↪ K) (right : Bool) (p : Fin 8) : Program K Unit :=
  let dst := l (costPortRegister right)
  bind (copy (l (costBaseRegister (costPortCode p).1)) dst (l 7)) fun _ =>
    pushWord dst (cnt true (costPortCode p).2)

-- The bound includes the copy and constant increment.
theorem loadCostPort_run (l : Fin 12 ↪ K) (S : Store K) (right : Bool) (p : Fin 8)
    (bases : Fin 3 → ℕ) (N : ℕ) (hN : ∀ i, bases i ≤ N)
    (hBase : ∀ i, S (l (costBaseRegister i)) = cnt true (bases i))
    (hDest : S (l (costPortRegister right)) = []) (hWork : S (l 7) = []) :
    Works (loadCostPort l right p) (2 * N + 4) S
      (some ((), update S (l (costPortRegister right)) (cnt true (costPortLabel bases p)))) := by
  let i := (costPortCode p).1
  let d := (costPortCode p).2
  let dst := l (costPortRegister right)
  let A := update S dst (cnt true (bases i))
  have ne {j k : Fin 12} (h : j ≠ k) : l j ≠ l k := fun e => h (l.injective e)
  have h₁ : ∀ (g : Fin 3) (r : Bool), costBaseRegister g ≠ costPortRegister r := by decide
  have h₂ : ∀ g : Fin 3, costBaseRegister g ≠ 7 := by decide
  have h₃ : ∀ r : Bool, costPortRegister r ≠ 7 := by decide
  have hCopy := addUnary_run (l (costBaseRegister i)) dst (l 7) (ne (h₁ i right)) (ne (h₂ i))
    (ne (h₃ right)) S (bases i) 0 (hBase i) hDest hWork
  rw [Nat.add_zero] at hCopy
  have hPush := pushWord_run dst (cnt true d) A
  have hDst : A dst = cnt true (bases i) := update_self _ _ _
  have hWord : cnt true d ++ cnt true (bases i) = cnt true (costPortLabel bases p) := by
    change List.replicate d true ++ List.replicate (bases i) true =
      List.replicate (bases i + d) true
    rw [← List.replicate_add, Nat.add_comm d]
  rw [hDst, hWord] at hPush
  simp only [A, update_idem] at hPush
  have h := bind_some (q := fun _ => pushWord dst (cnt true d)) hCopy hPush
  refine h.mono ?_
  have hi := hN i
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
