/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackRFProjectedDistance

/-!
# Connect the successful tree and leaf checks to exact raw RF comparison

The graph fields at the start of the comparison are precisely the six
original decoded fields, their canonical edge columns, and the padded mask
tables. The final leaf-fold counter supplies the unchanged source size.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- A successful original audit decode identifies its root guard and mask function.
theorem decodeTreeAudit_guard_mask {t : TreeCode} {d : RawTreeAudit} {a : TreeAudit t}
    (h : decodeTreeAudit t d = some a) : d.1 < t.1.length ∧ a.mask = audMask d.2.2.2 := by
  unfold decodeTreeAudit at h
  split at h
  · exact ⟨by assumption, (congrArg TreeAudit.mask (Option.some.inj h)).symm⟩
  · cases h

-- The exact full prepared store obtained after the matching stage has also succeeded.
def rfMatchedStore (k : Fin 171 ↪ K) (S : Store K) (t s : TreeCode) (rows : List ℕ) : Store K :=
  let l := rfLeafPhaseSlots k
  preparedLeafMatchStore (rfLeafMatchSlots.trans l) (bothTreesPrepared (rfTreePhaseSlots l) S t s)
    t rows

/-- **Actual bounded split comparison on the exact poststore of the original checks.**

Source: derived here. -/
theorem stackRFDistanceFromAudits_run (k : Fin 171 ↪ K) (S : Store K) (t s : TreeCode)
    (d e : RawTreeAudit) (a : TreeAudit t) (b : TreeAudit s) (rows : List ℕ) (B : ℕ)
    (ha : decodeTreeAudit t d = some a) (hb : decodeTreeAudit s e = some b)
    (ht : SimpleEdgeList t) (hm : IsLeafMatch t s rows)
    (hdl : decodeOneTreeHeader (rfLeftTreeSlots.trans (rfTreePhaseSlots (rfLeafPhaseSlots k))) S =
      some (t, d))
    (hdr : decodeOneTreeHeader (rfRightTreeSlots.trans (rfTreePhaseSlots (rfLeafPhaseSlots k))) S =
      some (s, e))
    (hRow : bitDecode (α := List ℕ) (S (k 1)) = some rows)
    (hLen : ∀ j, (S j).length ≤ B) (he : ∀ i : Fin 171, 104 ≤ i.val → S (k i) = []) :
    (stackRFProjectedDistance k).Runs (rfProjectedDistanceCost (preparedTreeWordBound B))
      (rfMatchedStore k S t s rows)
      (fun ans _ => ans = (bitDecode (α := Bool) (S (k 4))).map fun sign =>
        decide ((maskDistance a b rows : ℤ) ≤
          if sign then -(decodeNat (S (k 0)) : ℤ) else (decodeNat (S (k 0)) : ℤ))) := by
  let l := rfLeafPhaseSlots k
  let p := rfTreePhaseSlots l
  let f := rfLeafMatchSlots.trans l
  let T := bothTreesPrepared p S t s
  let U := rfMatchedStore k S t s rows
  let P := preparedTreeWordBound B
  let lt := rfLeftTreeSlots.trans p
  let rt := rfRightTreeSlots.trans p
  obtain ⟨hrl, hma⟩ := decodeTreeAudit_guard_mask ha
  obtain ⟨hrr, hmb⟩ := decodeTreeAudit_guard_mask hb
  have hL := bothTreesPrepared_left_at p S t s
  have hR := bothTreesPrepared_right_at p S t s
  have hbT := bothTreesPrepared_bound p S t s d e B hdl hdr hrl hrr hLen
  have hT (i : Fin 171) (hi : 104 ≤ i.val) : T (k i) = [] := by
    apply (bothTreesPrepared_outside p S t s (k i) _ _).trans (he i hi)
    · intro j
      apply k.injective.ne
      intro h
      have H := congrArg (fun z : Fin 171 => z.val) h
      change i.val = (rfLeftTreeSlots j).val at H
      have := (rfLeftTreeSlots j).isLt
      omega
    · intro j
      apply k.injective.ne
      intro h
      have H := congrArg (fun z : Fin 171 => z.val) h
      change i.val = (rfRightTreeSlots j).val at H
      have := (rfRightTreeSlots j).isLt
      omega
  have hKeep (i : Fin 171) (h₀ : i ≠ 17) (h₁ : i ≠ 104) (h₂ : i ≠ 105) (h₃ : i ≠ 106) :
      U (k i) = T (k i) := preparedLeafMatchStore_preserves f T t rows (k i)
    (k.injective.ne h₀) (k.injective.ne h₁) (k.injective.ne h₂) (k.injective.ne h₃)
  have hOriginal (i : Fin 104) (hi : i = 0 ∨ i = 1 ∨ i = 4) :
      T (p i) = S (p i) := by
    have H₁ : ∀ v : Fin 50, 2 ≤ (rfLeftTreeSlots v).val ∧ (rfLeftTreeSlots v).val ≠ 4 := by decide
    have H₂ : ∀ v : Fin 50, 2 ≤ (rfRightTreeSlots v).val ∧ (rfRightTreeSlots v).val ≠ 4 := by decide
    have disj (j : Fin 104) (hj : 2 ≤ j.val ∧ j.val ≠ 4) : i ≠ j := by
      rintro rfl
      rcases hi with h | h | h <;> rw [h] at hj <;> exact (by decide : ¬ _) hj
    exact bothTreesPrepared_outside p S t s (p i) (fun v => p.injective.ne (disj _ (H₁ v)))
      (fun v => p.injective.ne (disj _ (H₂ v)))
  have hUL : (U (k 105)).length = t.1.length := by
    have h : U (k 105) = List.replicate t.1.length true :=
      preparedLeafMatchStore_unary f T t rows (hT 105 (by decide))
    rw [h, List.length_replicate]
  have hUR : (U (k 61)).length = s.1.length := by
    have h : U (k 61) = List.replicate s.1.length true :=
      (hKeep 61 (by decide) (by decide) (by decide) (by decide)).trans (hR 7)
    rw [h, List.length_replicate]
  have hLsq : (U (k 23)).length = t.1.length * t.1.length := by
    have h : U (k 23) = (List.replicate t.1.length (List.replicate t.1.length true)).flatten :=
      (hKeep 23 (by decide) (by decide) (by decide) (by decide)).trans (hL 13)
    rw [h, length_repeatedWord, List.length_replicate]
  have hRsq : (U (k 67)).length = s.1.length * s.1.length := by
    have h : U (k 67) = (List.replicate s.1.length (List.replicate s.1.length true)).flatten :=
      (hKeep 67 (by decide) (by decide) (by decide) (by decide)).trans (hR 13)
    rw [h, length_repeatedWord, List.length_replicate]
  have hUe (i : Fin 171) (hi : 117 ≤ i.val) : U (k i) = [] := by
    have hn (n : Fin 171) (hn : n.val < 117) : i ≠ n := by intro h; rw [h] at hi; omega
    exact (hKeep i (hn 17 (by decide)) (hn 104 (by decide)) (hn 105 (by decide))
      (hn 106 (by decide))).trans (hT i (by omega))
  have hUb (i : Fin 171) (h₀ : i ≠ 17) (h₁ : i ≠ 104) (h₃ : i ≠ 106) :
      (U (k i)).length ≤ P := by
    by_cases hi : i = 105
    · subst i
      rw [hUL]
      have H : (T (k 17)).length ≤ P := hbT (k 17)
      have h17 : T (k 17) = List.replicate t.1.length true := hL 7
      rwa [h17, List.length_replicate] at H
    · rw [hKeep i h₀ h₁ hi h₃]
      exact hbT (k i)
  have hUrow : U (k 1) = S (k 1) :=
    (hKeep 1 (by decide) (by decide) (by decide) (by decide)).trans (hOriginal 1 (by decide))
  have hMaskL := (decodeOneTreeHeader_fields lt S t d hdl).2.2.2.2.2
  have hMaskR := (decodeOneTreeHeader_fields rt S s e hdr).2.2.2.2.2
  have h := stackRFProjectedDistance_run k U a b rows d.2.2.2 e.2.2.2 (S (lt 5)) (S (rt 5)) P
    ht hm hMaskL hMaskR hma hmb (by rw [hUrow]; exact hRow)
    ((hKeep 18 (by decide) (by decide) (by decide) (by decide)).trans (hL 8))
    ((hKeep 62 (by decide) (by decide) (by decide) (by decide)).trans (hR 8))
    ((hKeep 19 (by decide) (by decide) (by decide) (by decide)).trans (hL 9))
    hUL hUR ((hKeep 60 (by decide) (by decide) (by decide) (by decide)).trans (hR 6)) hLsq hRsq
    ((hKeep 24 (by decide) (by decide) (by decide) (by decide)).trans (hL 14))
    ((hKeep 68 (by decide) (by decide) (by decide) (by decide)).trans (hR 14)) hUe hUb
  have hSgn : U (k 4) = S (k 4) :=
    (hKeep 4 (by decide) (by decide) (by decide) (by decide)).trans (hOriginal 4 (by decide))
  have hMag : U (k 0) = S (k 0) :=
    (hKeep 0 (by decide) (by decide) (by decide) (by decide)).trans (hOriginal 0 (by decide))
  rwa [hSgn, hMag] at h

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
