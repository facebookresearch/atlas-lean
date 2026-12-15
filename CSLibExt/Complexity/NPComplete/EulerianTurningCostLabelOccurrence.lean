/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostOccurrenceFields
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostOccurrenceOutput
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingPrefixPipeline
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun

/-!
# Replacing a canonical literal by its two graph endpoint words

The prepared literal supplies its original name and polarity. Combining ordinal lookup, the
record table, the earlier-name count, and the folded slot arithmetic gives the two dense graph
labels. The operation also advances the earlier-name table and restores all work registers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The forward pair for a single literal's two terminal vertices. -/
def occurrenceWord (base size rank : ℕ) (p : Bool) : List Bool :=
  terminalPairWord (terminalLabel base size (clauseSlotNumber rank p 0) p)
    (terminalLabel base size (clauseSlotNumber rank p 1) (!p))

/-- The literal at slot 0 is replaced by its endpoint pair, and its name is added at slot 4. -/
noncomputable def labelOccurrence (l : Fin 24 ↪ K) : Program K Unit :=
  bind (occurrenceFields ((Fin.castLEEmb (by decide : 17 ≤ 24)).trans l)) (finishOccurrence l)

/-- A polynomial bound in the encoded input/name lengths and ring metadata table length. -/
def labelOccurrenceBound (N M : ℕ) : ℕ :=
  variableRecordBound N M + (N + 1) * (5 * N + 12) + 3 * N + 7 + 200 * (N + M + 1)

/-- The two labels produced by the actual machine and the preceding-name update are exact.
Only the literal and encountered-name stacks change. -/
theorem labelOccurrence_run (l : Fin 24 ↪ K) (S : Store K) (a : ℕ) (sign : Bool)
    (keys before : List (List Bool)) (sizes : List ℕ) (N M : ℕ)
    (hk : encodeNat a ∈ keys) (hSize : sizes.length = keys.length)
    (h₀ : S (l 0) = bitEncode (a, sign)) (h₁ : S (l 1) = [])
    (h₂ : S (l 2) = keys.flatMap delimit) (h₃ : S (l 3) = ringCountsWord sizes)
    (h₄ : S (l 4) = before.flatMap delimit) (hn₀ : (S (l 0)).length ≤ N)
    (hn₂ : (S (l 2)).length ≤ N) (hn₃ : (S (l 3)).length ≤ M) (hn₄ : (S (l 4)).length ≤ N)
    (he : ∀ i : Fin 24, 5 ≤ i.val → S (l i) = []) :
    let k := keys.idxOf (encodeNat a)
    let size := sizes.get ⟨k, hSize.symm ▸ List.idxOf_lt_length_of_mem hk⟩
    let base := 3 * (sizes.take k).sum
    let rank := numWordMatches (encodeNat a) before
    Works (labelOccurrence l) (labelOccurrenceBound N M) S
      (some ((), setTwo S (l 0) (l 4) (occurrenceWord base size rank sign)
        (delimit (encodeNat a) ++ S (l 4)))) := by
  dsimp only
  let p := (Fin.castLEEmb (by decide : 17 ≤ 24)).trans l
  let k := keys.idxOf (encodeNat a)
  have hk' : k < sizes.length := hSize.symm ▸ List.idxOf_lt_length_of_mem hk
  let size := sizes.get ⟨k, hk'⟩
  let base := 3 * (sizes.take k).sum
  let rank := numWordMatches (encodeNat a) before
  let T := occurrenceFieldsStore p S a size base rank
  let data := occurrenceWord base size rank sign
  let names := delimit (encodeNat a) ++ S (l 4)
  have hi (i : Fin 17) (hi : 5 ≤ i.val) : S (p i) = [] := he _ hi
  have hRead := occurrenceFields_run p S a sign keys before sizes N M hk hSize h₀ h₁ h₂ h₃ h₄
    hn₀ hn₂ hn₃ hn₄ hi
  have ne {i j : Fin 24} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hTform : T = update (setTwo (setTwo S (l 0) (l 1) [] (encodeNat a)) (l 5) (l 6)
      (cnt true size) (cnt true base)) (l 7) (cnt true rank) := rfl
  have ht₀ : T (l 0) = [] := by simp [hTform, setTwo]
  have ht₁ : T (l 1) = encodeNat a := by simp [hTform, setTwo]
  have ht₄ : T (l 4) = S (l 4) := by simp [hTform, setTwo]
  have ht₅ : T (l 5) = cnt true size := by simp [hTform, setTwo]
  have ht₆ : T (l 6) = cnt true base := by simp [hTform, setTwo]
  have ht₇ : T (l 7) = cnt true rank := update_self _ _ _
  have ht (i : Fin 24) (h : 17 ≤ i.val) : T (l i) = [] := by
    have hn (j : Fin 24) (hj : j.val < 17) : l i ≠ l j := by
      apply ne
      intro eq
      have h' := congrArg Fin.val eq
      omega
    change update (setTwo (setTwo S (l 0) (l 1) [] (encodeNat a)) (l 5) (l 6)
      (cnt true size) (cnt true base)) (l 7) (cnt true rank) (l i) = []
    simp only [setTwo, update_of_ne (hn 0 (by decide)), update_of_ne (hn 1 (by decide)),
      update_of_ne (hn 5 (by decide)), update_of_ne (hn 6 (by decide)),
      update_of_ne (hn 7 (by decide))]
    exact he i (by omega)
  have hFinish := finishOccurrence_run l T base size rank sign ht₀ ht₅ ht₆ ht₇ ht
  rw [ht₁, ht₄] at hFinish
  have hOut : clearWordsStore (occurrenceFieldRegisters l) (setTwo T (l 4) (l 0) names data) =
      setTwo S (l 0) (l 4) data names := by
    funext x
    by_cases hx : x ∈ occurrenceFieldRegisters l
    · rw [clearWordsStore, ite_eq_left hx]
      simp only [occurrenceFieldRegisters, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [setTwo, h₁]
      · simp [setTwo, he 5 (by decide)]
      · simp [setTwo, he 6 (by decide)]
      · simp [setTwo, he 7 (by decide)]
    rw [clearWordsStore, ite_eq_right hx]
    by_cases hx₀ : x = l 0
    · subst x; simp [setTwo]
    by_cases hx₄ : x = l 4
    · subst x; simp [setTwo]
    have hm (i : Fin 24) (hi : l i ∈ occurrenceFieldRegisters l) : x ≠ l i :=
      fun he => hx (he.symm ▸ hi)
    have hne₁ := hm 1 (by simp [occurrenceFieldRegisters])
    have hne₅ := hm 5 (by simp [occurrenceFieldRegisters])
    have hne₆ := hm 6 (by simp [occurrenceFieldRegisters])
    have hne₇ := hm 7 (by simp [occurrenceFieldRegisters])
    change setTwo (update (setTwo (setTwo S (l 0) (l 1) [] (encodeNat a)) (l 5) (l 6)
      (cnt true size) (cnt true base)) (l 7) (cnt true rank)) (l 4) (l 0) names data x = _
    simp only [setTwo, update_of_ne hx₀, update_of_ne hx₄, update_of_ne hne₁,
      update_of_ne hne₅, update_of_ne hne₆, update_of_ne hne₇]
  change Works (finishOccurrence l sign) _ T
    (some ((), clearWordsStore (occurrenceFieldRegisters l) (setTwo T (l 4) (l 0) names data)))
      at hFinish
  rw [hOut] at hFinish
  have h := bind_some (q := finishOccurrence l) hRead hFinish
  refine h.mono ?_
  have hN : (encodeNat a).length ≤ N := by
    have hEnc : S (l 0) = delimit (encodeNat a) ++ [sign] := h₀
    rw [hEnc, List.length_append, length_delimit] at hn₀
    omega
  have hm : 2 * sizes.sum + sizes.length ≤ M := by
    rwa [h₃, ringCountsWord_length] at hn₃
  have hsum : (sizes.take k).sum + size + (sizes.drop (k + 1)).sum = sizes.sum := by
    have hs : sizes.take k ++ size :: sizes.drop (k + 1) = sizes := by
      change sizes.take k ++ sizes[k] :: sizes.drop (k + 1) = sizes
      rw [← List.drop_eq_getElem_cons hk', List.take_append_drop]
    have hSum := congrArg List.sum hs
    simpa only [List.sum_append, List.sum_cons, Nat.add_assoc] using hSum
  have hb : base ≤ 3 * M := by dsimp only [base]; omega
  have hs : size ≤ M := by omega
  have hr : rank ≤ N := (List.length_filter_le _ _).trans ((frameCount_le before).trans (h₄ ▸ hn₄))
  have hLabels (j : Fin 2) (p : Bool) :
      terminalLabel base size (clauseSlotNumber rank sign j) p ≤ 4 * M + 8 * N + 5 := by
    let s := clauseSlotNumber rank sign j
    have hSlot : s ≤ 4 * N + 2 := by
      have hj := j.isLt
      dsimp only [s, clauseSlotNumber]
      split <;> omega
    have hp : p.toNat ≤ 1 := by cases p <;> decide
    change terminalLabel base size s p ≤ _
    unfold terminalLabel
    split <;> omega
  have ha := hLabels 0 sign
  have hd := hLabels 1 (!sign)
  unfold labelOccurrenceBound
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
