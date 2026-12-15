/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRailLabelsMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryTerms

/-!
# Computing cap-edge endpoint labels

Cap `i` joins output labels `base + 2*i` and `base + 2*i + 1`. The bounded traversal's done
register holds `i+1`; subtract two fixed markers after doubling. Only generated counts are
used, and the counter and output base remain unchanged.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The first endpoint combines the output vertex base with twice the completed counter. -/
def capLabelTerms (l : Fin 11 ↪ K) : List (UnaryTerm (l 3) (l 5)) :=
  let ne {i j : Fin 11} (h : i ≠ j) := fun e => h (l.injective e)
  [(⟨l 2, ne (by decide), ne (by decide)⟩, 1), (⟨l 1, ne (by decide), ne (by decide)⟩, 2)]

/-- Load the first endpoint, adjusting the done count to the zero-based cap index. -/
noncomputable def capLeftLabel (l : Fin 11 ↪ K) : Program K Unit :=
  bind (addUnaryTerms (l 3) (l 5) (capLabelTerms l)) fun _ =>
    bind (decrementUnary (l 3)) (fun _ => decrementUnary (l 3))

/-- Copy the first label and increment the copy. -/
noncomputable def capRightLabel (l : Fin 11 ↪ K) : Program K Unit :=
  bind (copy (l 3) (l 4) (l 5)) (fun _ => pushWord (l 4) [true])

/-- Load the exact pair of endpoints at slots 3 and 4. -/
noncomputable def capLabels (l : Fin 11 ↪ K) : Program K Unit :=
  bind (capLeftLabel l) (fun _ => capRightLabel l)

/-- The first endpoint computation is linear in the base and completed count. -/
theorem capLeftLabel_run (l : Fin 11 ↪ K) (S : Store K) (b i : ℕ)
    (h₁ : S (l 1) = cnt true (i + 1)) (h₂ : S (l 2) = cnt true b)
    (h₃ : S (l 3) = []) (h₅ : S (l 5) = []) :
    Works (capLeftLabel l) (2 * b + 4 * i + 17) S
      (some ((), update S (l 3) (cnt true (b + 2 * i)))) := by
  let x := b + 2 * (i + 1)
  let T := update S (l 3) (cnt true x)
  let U := update S (l 3) (cnt true (x - 1))
  have ne {j k : Fin 11} (h : j ≠ k) : l j ≠ l k := fun e => h (l.injective e)
  have hSrc : ∀ t ∈ capLabelTerms l, S t.1.val = cnt true (S t.1.val).length := by
    intro t ht
    simp only [capLabelTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp [h₂, cnt]
    · simp [h₁, cnt]
  have hAdd := addUnaryTerms_run (l 3) (l 5) (ne (by decide)) S (capLabelTerms l) 0 h₃ h₅ hSrc
  have hSum : unaryTermSum S (capLabelTerms l) = x := by
    simp [unaryTermSum, capLabelTerms, h₁, h₂, cnt, x]
  have hCost : unaryTermBound S (capLabelTerms l) = 2 * b + 4 * i + 13 := by
    simp [unaryTermBound, capLabelTerms, h₁, h₂, cnt]
    omega
  rw [hSum, hCost, Nat.zero_add] at hAdd
  have hFirst : Works (decrementUnary (l 3)) 2 T (some ((), U)) := by
    simpa only [T, U, update_idem] using decrementUnary_run (l 3) T x (update_self _ _ _)
  have hLast : Works (decrementUnary (l 3)) 2 U
      (some ((), update S (l 3) (cnt true (b + 2 * i)))) := by
    have h : x - 1 - 1 = b + 2 * i := by dsimp only [x]; omega
    simpa only [U, update_idem, h] using decrementUnary_run (l 3) U (x - 1) (update_self _ _ _)
  have h := bind_some (q := fun _ => bind (decrementUnary (l 3)) (fun _ => decrementUnary (l 3)))
    hAdd (bind_some (q := fun _ => decrementUnary (l 3)) hFirst hLast)
  exact h.mono (by omega)

/-- The right endpoint is one more than the left in the consecutive output block. -/
theorem capRightLabel_run (l : Fin 11 ↪ K) (S : Store K) (a : ℕ)
    (h₃ : S (l 3) = cnt true a) (h₄ : S (l 4) = []) (h₅ : S (l 5) = []) :
    Works (capRightLabel l) (2 * a + 3) S
      (some ((), update S (l 4) (cnt true (a + 1)))) := by
  have ne {j k : Fin 11} (h : j ≠ k) : l j ≠ l k := fun e => h (l.injective e)
  let T := update S (l 4) (cnt true a)
  have hCopy := addUnary_run (l 3) (l 4) (l 5) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S a 0 h₃ h₄ h₅
  rw [Nat.add_zero] at hCopy
  have ht : T (l 4) = cnt true a := update_self _ _ _
  have hp := pushWord_run (l 4) [true] T
  rw [ht] at hp
  change Works (pushWord (l 4) [true]) 1 T (some ((), update T (l 4) (cnt true (a + 1)))) at hp
  have h : update T (l 4) (cnt true (a + 1)) = update S (l 4) (cnt true (a + 1)) := by
    simp only [T, update_idem]
  rw [h] at hp
  have hr := bind_some (q := fun _ => pushWord (l 4) [true]) hCopy hp
  exact hr.mono (by omega)

/-- Both label calculations compose in the expected linear time. -/
theorem capLabels_run (l : Fin 11 ↪ K) (S : Store K) (b i : ℕ)
    (h₁ : S (l 1) = cnt true (i + 1)) (h₂ : S (l 2) = cnt true b)
    (h₃ : S (l 3) = []) (h₄ : S (l 4) = []) (h₅ : S (l 5) = []) :
    Works (capLabels l) (4 * b + 8 * i + 20) S
      (some ((), setTwo S (l 3) (l 4) (cnt true (b + 2 * i)) (cnt true (b + 2 * i + 1)))) := by
  let T := update S (l 3) (cnt true (b + 2 * i))
  have ne {j k : Fin 11} (h : j ≠ k) : l j ≠ l k := fun e => h (l.injective e)
  have hLeft := capLeftLabel_run l S b i h₁ h₂ h₃ h₅
  have hRight := capRightLabel_run l T (b + 2 * i) (update_self _ _ _)
    ((update_of_ne (ne (by decide)) _ _).trans h₄) ((update_of_ne (ne (by decide)) _ _).trans h₅)
  exact (bind_some (q := fun _ => capRightLabel l) hLeft hRight).mono (by omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
