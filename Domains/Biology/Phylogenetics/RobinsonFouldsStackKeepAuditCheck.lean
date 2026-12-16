/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackPreparedAuditCheck

/-!
# Validate the original prepared audit while keeping all prepared data

Copy the physical vertex count into the rank scan's private fuel. After
successful shape and mask checks, clear the two final index words. All
prepared fields are then unchanged for the leaf and distance phases.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Check the complete original prepared audit and restore all successful scratch.**

Source: derived here. -/
noncomputable def stackCheckAuditKeepingData (shape : Fin 35 ↪ K) (m : Fin 36 ↪ K) :
    Program K Unit :=
  bind (copy (shape 20) (shape 33) (shape 34)) fun _ =>
    bind (stackCheckPreparedAudit shape m) fun _ =>
      bind (clear (shape 18)) fun _ => clear (shape 22)

-- Charge the fuel copy, entire check, and two final scratch clears.
def keepAuditCheckCost (B n masks keys : ℕ) : ℕ := 2 * B + 2 +
  ((preparedShapeCost B + preparedMasksCost n masks keys) + (B + 1 + (B + 1)))

open Classical in
/-- **Actual bounded original audit check with a completely preserved successful store.**

Source: derived here. -/
theorem stackCheckAuditKeepingData_run (shape : Fin 35 ↪ K) (m : Fin 36 ↪ K) (S : Store K)
    (t : TreeCode) (hSimple : SimpleEdgeList t) (root : Fin t.1.length)
    (ranks parents masks : List ℕ) (rawRank rawParent rawMasks : List Bool) (B : ℕ)
    (hr : bitDecode (α := List ℕ) rawRank = some ranks)
    (hp : bitDecode (α := List ℕ) rawParent = some parents)
    (hm : bitDecode (α := List ℕ) rawMasks = some masks) (hd : AuditWorkspacesDisjoint shape m)
    (h6 : S (shape 6) = bitEncode (t.2.map undirectedEdgeKey))
    (h11 : S (shape 11) = encodeNat t.1.length) (h12 : S (shape 12) = encodeNat root.val)
    (h18 : S (shape 18) = []) (h20 : (S (shape 20)).length = t.1.length)
    (h21 : S (shape 21) = rawParent ++ List.replicate t.1.length false) (h22 : S (shape 22) = [])
    (h32 : S (shape 32) = rawRank ++ List.replicate t.1.length false)
    (h33 : S (shape 33) = []) (h34 : S (shape 34) = [])
    (he : ∀ i, i ∉ rawRankRowInputs → S (rankRowScanStacks shape i) = [])
    (hB : ∀ i, (S (shape i)).length ≤ B)
    (hm8 : (S (m 8)).length = t.1.length) (hm9 : (S (m 9)).length = t.1.length * t.1.length)
    (hm10 : S (m 10) = rawMasks ++ List.replicate (t.1.length * t.1.length * t.1.length) false)
    (hm11 : S (m 11) = bitEncode (t.2.map undirectedEdgeKey))
    (hme : ∀ i : Fin 36, i.val < 8 ∨ 12 ≤ i.val → S (m i) = []) :
    Works (stackCheckAuditKeepingData shape m)
      (keepAuditCheckCost B t.1.length (S (m 10)).length (S (m 11)).length) S
      (if (decodedPreparedAudit t root ranks parents masks).Valid then some ((), S) else none) := by
  let a := decodedPreparedAudit t root ranks parents masks
  let n := t.1.length
  let T := update S (shape 33) (S (shape 20))
  let F := rankScanCounterStacks shape
  let U := counterStore F T 0 n
  let V := update U (shape 18) []
  let P := copy (shape 20) (shape 33) (shape 34)
  let Q := stackCheckPreparedAudit shape m
  let R := bind (clear (shape 18)) fun _ => clear (shape 22)
  let C := preparedShapeCost B + preparedMasksCost n (S (m 10)).length (S (m 11)).length
  have hnB : n ≤ B := by
    have h := hB 20
    rw [h20] at h
    exact h
  have hT {i : Fin 35} (hi : i ≠ 33) : T (shape i) = S (shape i) :=
    update_of_ne (shape.injective.ne hi) _ _
  have hT33 : T (shape 33) = S (shape 20) := update_self _ _ _
  have hCopyRaw := copy_run (shape 20) (shape 33) (shape 34) (shape.injective.ne (by decide))
    (shape.injective.ne (by decide)) (shape.injective.ne (by decide)) S h34
  have hP : Works P (2 * B + 2) S (some ((), T)) := by
    have H : Works P (2 * n + 2) S (some ((), T)) := by
      simpa only [h20, h33, List.append_nil] using hCopyRaw
    exact H.mono (by omega)
  have hM (i : Fin 36) : T (m i) = S (m i) := update_of_ne (hd i).1 _ _
  have hTL (i : Fin 35) : (T (shape i)).length ≤ B := by
    by_cases h : i = 33
    · subst i
      rw [hT33, h20]
      exact hnB
    · rw [hT h]
      exact hB i
  have hTe (i : Fin 33) (hi : i ∉ rawRankRowInputs) : T (rankRowScanStacks shape i) = [] := by
    let j : Fin 35 := Fin.castLE (by decide : 33 ≤ 35) i
    have hj : j.val < 33 := i.isLt
    have hne : j ≠ 33 := by intro H; rw [H] at hj; omega
    exact (hT hne).trans (he i hi)
  have hq := stackCheckPreparedAudit_run shape m T t hSimple root ranks parents masks
    rawRank rawParent rawMasks B hr hp hm hd
    ((hT (by decide)).trans h6) ((hT (by decide)).trans h11) ((hT (by decide)).trans h12)
    ((hT (by decide)).trans h18) ((congrArg List.length (hT (by decide))).trans h20)
    ((hT (by decide)).trans h21) ((hT (by decide)).trans h22)
    ((hT (by decide)).trans h32) ((congrArg List.length hT33).trans h20)
    ((hT (by decide)).trans h34) hTe hTL ((congrArg List.length (hM 8)).trans hm8)
    ((congrArg List.length (hM 9)).trans hm9) ((hM 10).trans hm10) ((hM 11).trans hm11)
    (fun i hi => (hM i).trans (hme i hi))
  have hQ : Works Q C T (if a.Valid then some ((), U) else none) := by
    change Works Q (preparedShapeCost B + preparedMasksCost n (T (m 10)).length (T (m 11)).length)
      T (if a.Valid then some ((), U) else none) at hq
    rwa [hM 10, hM 11] at hq
  change Works (bind P (fun _ => bind Q (fun _ => R))) (2 * B + 2 + (C + (B + 1 + (B + 1)))) S _
  by_cases hValid : a.Valid
  · rw [ite_eq_left hValid] at hQ
    have hu18 : U (shape 18) = encodeNat n := by
      change (update (setTwo T (shape 33) (shape 18) ((T (shape 33)).drop n) (encodeNat (0 + n)))
        (shape 22) (List.replicate n true ++ T (shape 22))) (shape 18) = _
      simp only [setTwo, Nat.zero_add, update_self,
        update_of_ne (shape.injective.ne (by decide : (18 : Fin 35) ≠ 22))]
    have hv22 : V (shape 22) = List.replicate n true := by
      have h₁ : shape 22 ≠ shape 18 := shape.injective.ne (by decide)
      have h₂ : T (shape 22) = [] := (hT (by decide)).trans h22
      change (update (update (setTwo T (shape 33) (shape 18) ((T (shape 33)).drop n)
        (encodeNat (0 + n))) (shape 22) (List.replicate n true ++ T (shape 22)))
          (shape 18) []) (shape 22) = _
      simp only [update_of_ne h₁, update_self, h₂, List.append_nil]
    have hBack : update V (shape 22) [] = S := by
      have hDrop : (T (shape 33)).drop n = [] := by
        rw [hT33, ← show (S (shape 20)).length = n from h20, List.drop_length]
      funext j
      by_cases h₂₂ : j = shape 22
      · subst j
        simp only [update_self, h22]
      by_cases h₁₈ : j = shape 18
      · subst j
        simp only [V, update_of_ne h₂₂, update_self, h18]
      change (update (update (update (setTwo T (shape 33) (shape 18) ((T (shape 33)).drop n)
        (encodeNat (0 + n))) (shape 22) (List.replicate n true ++ T (shape 22))) (shape 18) [])
          (shape 22) []) j = S j
      by_cases h₃₃ : j = shape 33
      · subst j
        simp only [setTwo, update_of_ne h₂₂, update_of_ne h₁₈, update_self, hDrop, h33]
      simp only [T, setTwo, update_of_ne h₂₂, update_of_ne h₁₈, update_of_ne h₃₃]
    have hClear1 := clear_run (shape 18) U
    rw [hu18] at hClear1
    have hLen : (encodeNat n).length ≤ B := by
      rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
      exact hnB.trans_lt (Nat.lt_pow_self (by decide : 1 < 2))
    have hClear2 := clear_run (shape 22) V
    rw [hv22, List.length_replicate, hBack] at hClear2
    have hR : Works R (B + 1 + (B + 1)) U (some ((), S)) :=
      bind_some (q := fun _ : Unit => clear (shape 22))
        (hClear1.mono (Nat.add_le_add_right hLen 1))
        (hClear2.mono (Nat.add_le_add_right hnB 1))
    change Works _ _ S (if a.Valid then some ((), S) else none)
    rw [ite_eq_left hValid]
    exact bind_some (q := fun _ : Unit => bind Q fun _ => R) hP
      (bind_some (q := fun _ : Unit => R) hQ hR)
  · rw [ite_eq_right hValid] at hQ
    change Works _ _ S (if a.Valid then some ((), S) else none)
    rw [ite_eq_right hValid]
    have H := bind_some (q := fun _ : Unit => bind Q fun _ => R) hP
      (bind_none (q := fun _ : Unit => R) hQ)
    exact H.mono (by omega)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
