/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostTemplateRowEmit
public import Mathlib.Tactic.FinCases

/-!
# Emitting every row of a clause preparation template

For each prepared row, finish the reverse clause word, turn it forward using a temporary stack,
and emit one canonical outer frame. The count of rows is finite control data, while the frame
payloads may be arbitrarily long binary words. The run theorem controls both lengths separately.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open ClausePreparation StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Use the first seven slots of the formula layout for its literal printer. -/
def rowLayout (l : Fin 9 ↪ K) : Fin 7 ↪ K :=
  ⟨fun i => l ⟨i.val, by have := i.isLt; omega⟩, fun _ _ h =>
    Fin.ext (congrArg (fun x : Fin 9 => x.val) (l.injective h))⟩

/-- Emit a raw clause, then add its outer frame to the reversed formula word. -/
noncomputable def emitTemplateClause (l : Fin 9 ↪ K) (row : List (ℕ × Bool)) : Program K Unit :=
  bind (emitTemplateRow (rowLayout l) row) fun _ =>
    bind (move (l 6) (l 7)) fun _ => frame (l 7) (l 8)

/-- Emit each of the finite template's clauses into the reversed formula accumulator. -/
noncomputable def emitTemplateFormula (l : Fin 9 ↪ K) : List (List (ℕ × Bool)) → Program K Unit
  | [] => pure ()
  | row :: rows => bind (emitTemplateClause l row) (fun _ => emitTemplateFormula l rows)

/-- All name registers are present and the scratch region can be reused for another clause. -/
def TemplateReady (l : Fin 9 ↪ K) (names : Fin 3 → ℕ) (B : ℕ) (S : Store K) : Prop :=
  (∀ i, S (templateNameRegister (rowLayout l) i) = encodeNat (names i + 3)) ∧
  (∀ i, (S (templateNameRegister (rowLayout l) i)).length ≤ B) ∧
  S (l 3) = [] ∧ S (l 4) = [] ∧ S (l 5) = [] ∧ S (l 6) = [] ∧ S (l 7) = []

omit [DecidableEq K] in
private theorem neq_slot (l : Fin 9 ↪ K) {i j : Fin 9} (h : i ≠ j) : l i ≠ l j :=
  fun he => h (l.injective he)

omit [DecidableEq K] in
private theorem name_reg_ne (l : Fin 9 ↪ K) (i : Fin 3) (j : Fin 9) (hj : 3 ≤ j.val) :
    templateNameRegister (rowLayout l) i ≠ l j := by
  intro h
  have he := congrArg Fin.val (l.injective h)
  have hi := i.isLt
  change i.val = j.val at he
  omega

private theorem templateReady_update (l : Fin 9 ↪ K) (names : Fin 3 → ℕ) (B : ℕ)
    (S : Store K) (h : TemplateReady l names B S) (bits : List Bool) :
    TemplateReady l names B (update S (l 8) bits) := by
  have ne (i : Fin 3) := name_reg_ne l i 8 (by decide)
  rcases h with ⟨hn, hb, h₃, h₄, h₅, h₆, h₇⟩
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [update_of_ne (ne i)]
    exact hn i
  · rw [update_of_ne (ne i)]
    exact hb i
  · rwa [update_of_ne (neq_slot l (by decide))]
  · rwa [update_of_ne (neq_slot l (by decide))]
  · rwa [update_of_ne (neq_slot l (by decide))]
  · rwa [update_of_ne (neq_slot l (by decide))]
  · rwa [update_of_ne (neq_slot l (by decide))]

/-- The exact cost of framing one template row is controlled by its literal count and encoded
payload bound. The finished word is prepended to the existing formula accumulator. -/
theorem emitTemplateClause_run (l : Fin 9 ↪ K) (S : Store K) (B D R : ℕ) (names : Fin 3 → ℕ)
    (row : List (ℕ × Bool)) (hsmall : ∀ lit ∈ row, lit.1 < 6) (hbase : 2 ≤ B)
    (hD : row.length ≤ D) (hR : (bitEncode (row.map (instantiateTemplate names))).length ≤ R)
    (h : TemplateReady l names B S) :
    Works (emitTemplateClause l row) ((D + 1) * (8 * B + 13) + 2 * (R + 1)) S
      (some ((), update S (l 8)
        ((delimit (bitEncode (row.map (instantiateTemplate names)))).reverse ++ S (l 8)))) := by
  obtain ⟨hn, hb, h₃, h₄, h₅, h₆, h₇⟩ := h
  let p := rowLayout l
  let word := bitEncode (row.map (instantiateTemplate names))
  obtain ⟨U, hU, hU₃, hU₄, hU₅, hU₆, hUn, hUframe⟩ :=
    emitTemplateRow_run p S B names row hsmall hbase hn hb h₃ h₄ h₅
  have hn₆ : U (l 6) = word.reverse := by
    change U (l 6) = word.reverse ++ S (l 6) at hU₆
    simpa only [h₆, List.append_nil] using hU₆
  have hUeq : U = update S (l 6) word.reverse := by
    funext k
    by_cases hk : k = l 6
    · subst k; simpa using hn₆
    rw [update_of_ne hk]
    by_cases hkp : k ∈ Set.range p
    · obtain ⟨i, hi⟩ := hkp
      rw [← hi] at hk ⊢
      fin_cases i
      · exact hUn 0
      · exact hUn 1
      · exact hUn 2
      · exact hU₃.trans h₃.symm
      · exact hU₄.trans h₄.symm
      · exact hU₅.trans h₅.symm
      · exact (hk rfl).elim
    · exact hUframe k hkp
  let V := setTwo U (l 6) (l 7) [] ((U (l 6)).reverse ++ U (l 7))
  have hV7 : V (l 7) = word := by
    simp [V, setTwo, hUeq, h₇, neq_slot l (show (7 : Fin 9) ≠ 6 by decide)]
  have hV8 : V (l 8) = S (l 8) := by
    simp [V, setTwo, hUeq, neq_slot l (show (8 : Fin 9) ≠ 6 by decide),
      neq_slot l (show (8 : Fin 9) ≠ 7 by decide)]
  have hm := move_run (l 6) (l 7) (neq_slot l (by decide)) U
  have hf := frame_run (l 7) (l 8) (neq_slot l (by decide)) V
  let W := setTwo V (l 7) (l 8) [] ((delimit word).reverse ++ S (l 8))
  have hW : W = update S (l 8) ((delimit word).reverse ++ S (l 8)) := by
    funext k
    by_cases hk : k = l 8
    · subst k; simp [W, setTwo]
    change update (update V (l 7) []) (l 8) ((delimit word).reverse ++ S (l 8)) k =
      update S (l 8) ((delimit word).reverse ++ S (l 8)) k
    rw [update_of_ne hk, update_of_ne hk]
    by_cases hk7 : k = l 7
    · subst k; simp [h₇]
    rw [update_of_ne hk7]
    unfold V setTwo
    rw [update_of_ne hk7]
    by_cases hk6 : k = l 6
    · subst k; simp [h₆]
    · rw [update_of_ne hk6, hUeq, update_of_ne hk6]
  have hf' : Works (frame (l 7) (l 8)) ((V (l 7)).length + 1) V (some ((), W)) := by
    simpa only [hV7, hV8, W] using hf
  unfold emitTemplateClause
  rw [← hW]
  refine (bind_some hU (bind_some hm hf')).mono ?_
  have hRow := Nat.mul_le_mul_right (8 * B + 13) (Nat.add_le_add_right hD 1)
  have hR' : word.length ≤ R := hR
  rw [hn₆, hV7, List.length_reverse]
  omega

/-- The actual machine emits the canonical outer frames for every padding row. The theorem's
input-size parameters bound both the stored binary names and the generated clause words. -/
theorem emitTemplateFormula_run (l : Fin 9 ↪ K) (S : Store K)
    (B D R : ℕ) (names : Fin 3 → ℕ) (rows : List (List (ℕ × Bool))) (hbase : 2 ≤ B)
    (hsmall : ∀ row ∈ rows, ∀ lit ∈ row, lit.1 < 6)
    (hD : ∀ row ∈ rows, row.length ≤ D)
    (hR : ∀ row ∈ rows, (bitEncode (row.map (instantiateTemplate names))).length ≤ R)
    (h : TemplateReady l names B S) :
    Works (emitTemplateFormula l rows)
      ((rows.length + 1) * ((D + 1) * (8 * B + 13) + 2 * (R + 1))) S
      (some ((), update S (l 8)
        ((bitEncode (rows.map (List.map (instantiateTemplate names)))).reverse ++ S (l 8)))) := by
  let step := (D + 1) * (8 * B + 13) + 2 * (R + 1)
  induction rows generalizing S with
  | nil =>
    have he : update S (l 8)
        ((bitEncode (([] : List (List (ℕ × Bool))).map
          (List.map (instantiateTemplate names)))).reverse ++ S (l 8)) = S := update_eq_self _ _
    rw [he]
    refine (pure_run () S).mono ?_
    simp
    omega
  | cons row rows ih =>
    let bits := (delimit (bitEncode (row.map (instantiateTemplate names)))).reverse ++ S (l 8)
    let U := update S (l 8) bits
    have hu := emitTemplateClause_run l S B D R names row (hsmall _ (by simp)) hbase
      (hD _ (by simp)) (hR _ (by simp)) h
    have hr := ih U (fun c hc => hsmall c (by simp [hc]))
      (fun c hc => hD c (by simp [hc])) (fun c hc => hR c (by simp [hc]))
      (templateReady_update l names B S h bits)
    have he : update U (l 8)
          ((bitEncode (rows.map (List.map (instantiateTemplate names)))).reverse ++ U (l 8)) =
        update S (l 8)
          ((bitEncode ((row :: rows).map (List.map (instantiateTemplate names)))).reverse ++
            S (l 8)) := by
      change update (update S (l 8) bits) (l 8)
          ((bitEncode (rows.map (List.map (instantiateTemplate names)))).reverse ++ U (l 8)) =
        update S (l 8) ((delimit (bitEncode (row.map (instantiateTemplate names))) ++
          bitEncode (rows.map (List.map (instantiateTemplate names)))).reverse ++ S (l 8))
      simp [U, bits, List.reverse_append, List.append_assoc]
    rw [← he, emitTemplateFormula]
    refine (bind_some hu hr).mono ?_
    change step + (rows.length + 1) * step ≤ ((row :: rows).length + 1) * step
    have he' : (row :: rows).length + 1 = 1 + (rows.length + 1) := by
      simp only [List.length_cons]
      omega
    rw [he']
    exact le_of_eq (by simpa only [one_mul] using (Nat.add_mul 1 (rows.length + 1) step).symm)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
