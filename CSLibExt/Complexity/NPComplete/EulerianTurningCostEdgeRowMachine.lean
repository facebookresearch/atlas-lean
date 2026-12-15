/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRow

/-!
# Printing one ordered pair of endpoint labels

The two fields are the numeric positions of the endpoints. The first is delimited and the
second is raw; the entire pair is framed as one row of the canonical edge list. Repeated
uses of the same pair preserve its multiple rows, so parallel edges are not collapsed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The endpoint row work area is slots 2–5. -/
def edgeRowWork (l : Fin 7 ↪ K) : Fin 4 ↪ K :=
  ⟨fun i => l ⟨2 + i.val, by have := i.isLt; omega⟩, fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg (fun k : Fin 7 => k.val) (l.injective h)))⟩

omit [DecidableEq K] in
/-- The two endpoint registers and the output register lie outside the row workspace. -/
theorem rowOutside (l : Fin 7 ↪ K) (j : Fin 7) (hj : j.val < 2 ∨ 6 ≤ j.val) :
    l j ∉ Set.range (edgeRowWork l) := by
  rintro ⟨i, hi⟩
  have h := congrArg (fun k : Fin 7 => k.val) (l.injective hi)
  change 2 + i.val = j.val at h
  have hi' := i.isLt
  omega

/-- The exact field order of the canonical pair encoder. -/
def edgeLabelFields (l : Fin 7 ↪ K) : UnaryFields (edgeRowWork l) :=
  [(⟨l 0, rowOutside l 0 (by decide)⟩, true), (⟨l 1, rowOutside l 1 (by decide)⟩, false)]

/-- Append the row whose endpoints are in unary in slots 0 and 1 to the reverse list in slot 6. -/
noncomputable def emitEdgeRow (l : Fin 7 ↪ K) : Program K Unit :=
  emitUnaryRow (edgeRowWork l) (edgeLabelFields l) (l 6)

/-- The endpoint row has its exact canonical encoding and a genuine step bound. -/
theorem emitEdgeRow_run (l : Fin 7 ↪ K) (S : Store K) (a b N : ℕ) (ha : a ≤ N) (hb : b ≤ N)
    (hₐ : S (l 0) = cnt true a) (hᵦ : S (l 1) = cnt true b)
    (he : ∀ i : Fin 4, S (edgeRowWork l i) = []) :
    Works (emitEdgeRow l) (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) S
      (some ((), update S (l 6) ((delimit (bitEncode (a, b))).reverse ++ S (l 6)))) := by
  have hnₐ : (S (l 0)).length = a := by simp [hₐ, cnt]
  have hnᵦ : (S (l 1)).length = b := by simp [hᵦ, cnt]
  have hfield : ∀ p ∈ edgeLabelFields l,
      S p.1.val = cnt true (S p.1.val).length ∧ (S p.1.val).length ≤ N := by
    intro p hp
    simp only [edgeLabelFields, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨(congrArg (cnt true) hnₐ).symm ▸ hₐ, hnₐ ▸ ha⟩
    · exact ⟨(congrArg (cnt true) hnᵦ).symm ▸ hᵦ, hnᵦ ▸ hb⟩
  have h := emitUnaryRow_run (edgeRowWork l) (edgeLabelFields l) (l 6) S N
    (rowOutside l 6 (by decide)) he hfield
  have hw : fieldsWord (edgeLabelFields l) S = bitEncode (a, b) := by
    change delimit (encodeNat (S (l 0)).length) ++ (encodeNat (S (l 1)).length ++ []) = _
    rw [hnₐ, hnᵦ, List.append_nil]
    rfl
  rw [hw] at h
  exact h

/-- Repeat an endpoint row a fixed number of times, retaining separate edge positions. -/
noncomputable def repeatEdgeRow (l : Fin 7 ↪ K) : ℕ → Program K Unit
  | 0 => pure ()
  | n + 1 => bind (emitEdgeRow l) (fun _ => repeatEdgeRow l n)

/-- Emit exactly the canonical list of repeated rows. The static repetition count does not
come from an input variable name. -/
theorem repeatEdgeRow_run (l : Fin 7 ↪ K) (n : ℕ) (S : Store K) (a b N : ℕ)
    (ha : a ≤ N) (hb : b ≤ N) (hₐ : S (l 0) = cnt true a) (hᵦ : S (l 1) = cnt true b)
    (he : ∀ i : Fin 4, S (edgeRowWork l i) = []) :
    Works (repeatEdgeRow l n) (n * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 1) S
      (some ((), update S (l 6) ((bitEncode (List.replicate n (a, b))).reverse ++ S (l 6)))) := by
  let B := 2 * (N * (2 * N + 3) + 6 * N + 5) + 3
  induction n generalizing S with
  | zero =>
    change Works (pure ()) (0 * B + 1) S (some ((), update S (l 6) ([] ++ S (l 6))))
    simpa only [Nat.zero_mul, Nat.zero_add, List.nil_append, update_eq_self] using pure_run () S
  | succ n ih =>
    let w := delimit (bitEncode (a, b))
    let T := update S (l 6) (w.reverse ++ S (l 6))
    have ne {i : Fin 7} (h : i ≠ 6) : l i ≠ l 6 := fun e => h (l.injective e)
    have h₁ : Works (emitEdgeRow l) B S (some ((), T)) := emitEdgeRow_run l S a b N ha hb hₐ hᵦ he
    have htₐ : T (l 0) = cnt true a := (update_of_ne (ne (by decide)) _ _).trans hₐ
    have htᵦ : T (l 1) = cnt true b := (update_of_ne (ne (by decide)) _ _).trans hᵦ
    have ht (i : Fin 4) : T (edgeRowWork l i) = [] := by
      have hout : l 6 ≠ edgeRowWork l i := fun e => rowOutside l 6 (by decide) ⟨i, e.symm⟩
      exact (update_of_ne hout.symm _ _).trans (he i)
    have hRest := ih T htₐ htᵦ ht
    change Works (repeatEdgeRow l (n + 1)) ((n + 1) * B + 1) S _
    have hT : T (l 6) = w.reverse ++ S (l 6) := update_self _ _ _
    have hWord : bitEncode (List.replicate (n + 1) (a, b)) =
        w ++ bitEncode (List.replicate n (a, b)) := by
      rw [List.replicate_succ]
      rfl
    rw [hWord, List.reverse_append, List.append_assoc]
    have hU : update T (l 6) ((bitEncode (List.replicate n (a, b))).reverse ++ T (l 6)) =
        update S (l 6)
          ((bitEncode (List.replicate n (a, b))).reverse ++ (w.reverse ++ S (l 6))) := by
      rw [hT]
      simp only [T, update_idem]
    rw [hU] at hRest
    have hBoth := bind_some (q := fun _ => repeatEdgeRow l n) h₁ hRest
    refine hBoth.mono ?_
    change B + (n * B + 1) ≤ (n + 1) * B + 1
    rw [Nat.succ_mul]
    omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
