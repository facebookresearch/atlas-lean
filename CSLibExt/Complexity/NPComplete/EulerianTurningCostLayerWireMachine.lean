/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRepresentativeWire
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostDeletedRankMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostLayerNumbering
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackClearWords

/-!
# Computing an interior wire endpoint's exact graph label

Select the switch representative, take its retained rank, and add the numeric base of the layer.
The proof accounts for both unary comparisons and reclaims the two generated indices. The
chosen representative corresponds to the existing numbered graph, including switched wires.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- A wire's label relative to the beginning of its layer. -/
def layerWireLabel (base a b w : ℕ) : ℕ := base + retainedWireRank b (representativeWire a b w)

/-- Locate the first, second and current wire indices at 1–3 and representative at 4. -/
def wireRepresentativeIndices : Fin 7 ↪ Fin 10 where
  toFun i := match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 7
    | 5 => 8
    | _ => 9
  inj' := by decide

/-- Locate the representative at 4, deleted position at 2 and computed rank at 5. -/
def wireRankIndices : Fin 6 ↪ Fin 10 where
  toFun i := match i.val with
    | 0 => 4
    | 1 => 2
    | 2 => 5
    | 3 => 7
    | 4 => 8
    | _ => 9
  inj' := by decide

/-- Convert the base and loaded rank into the output label and discard both temporary indices. -/
noncomputable def writeLayerWireLabel (l : Fin 10 ↪ K) : Program K Unit :=
  bind (copy (l 0) (l 6) (l 9)) fun _ =>
    bind (copy (l 5) (l 6) (l 9)) (fun _ => clearWords [l 4, l 5])

/-- From the exact loaded counters, the final write and cleanup change only the output. -/
theorem writeLayerWireLabel_run (l : Fin 10 ↪ K) (S : Store K) (base rep rank : ℕ)
    (hb : S (l 0) = cnt true base) (he₄ : S (l 4) = []) (he₅ : S (l 5) = [])
    (he₆ : S (l 6) = []) (he₉ : S (l 9) = []) :
    Works (writeLayerWireLabel l) (2 * base + 3 * rank + rep + 7)
      (setTwo S (l 4) (l 5) (cnt true rep) (cnt true rank))
      (some ((), update S (l 6) (cnt true (base + rank)))) := by
  let T := setTwo S (l 4) (l 5) (cnt true rep) (cnt true rank)
  let U := update T (l 6) (cnt true base)
  let V := update T (l 6) (cnt true (base + rank))
  have ne {i j : Fin 10} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have ht₀ : T (l 0) = cnt true base := by simp [T, setTwo, hb]
  have ht₆ : T (l 6) = [] := by simp [T, setTwo, he₆]
  have ht₉ : T (l 9) = [] := by simp [T, setTwo, he₉]
  have hBase := addUnary_run (l 0) (l 6) (l 9) (ne (by decide)) (ne (by decide))
    (ne (by decide)) T base 0 ht₀ ht₆ ht₉
  rw [Nat.add_zero] at hBase
  have hu₅ : U (l 5) = cnt true rank :=
    (update_of_ne (ne (by decide)) _ _).trans (update_self _ _ _)
  have hu₆ : U (l 6) = cnt true base := update_self _ _ _
  have hu₉ : U (l 9) = [] := (update_of_ne (ne (by decide)) _ _).trans ht₉
  have hRank : Works (copy (l 5) (l 6) (l 9)) (2 * rank + 2) U (some ((), V)) := by
    simpa only [V, U, update_idem, Nat.add_comm rank base] using
      addUnary_run (l 5) (l 6) (l 9) (ne (by decide)) (ne (by decide)) (ne (by decide))
        U rank base hu₅ hu₆ hu₉
  have hClear := clearWords_run [l 4, l 5] V
  have hv₄ : V (l 4) = cnt true rep := by simp [V, T, setTwo]
  have hv₅ : V (l 5) = cnt true rank := by simp [V, T, setTwo]
  have hl : clearWordsBound [l 4, l 5] V = rep + rank + 3 := by
    simp [clearWordsBound, hv₄, hv₅, cnt]
    omega
  have hStore : clearWordsStore [l 4, l 5] V = update S (l 6) (cnt true (base + rank)) := by
    funext k
    by_cases hk₄ : k = l 4
    · subst k; simp [clearWordsStore, he₄]
    by_cases hk₅ : k = l 5
    · subst k; simp [clearWordsStore, he₅]
    by_cases hk₆ : k = l 6
    · subst k; simp [clearWordsStore, V]
    simp [clearWordsStore, V, T, setTwo, hk₄, hk₅, hk₆]
  rw [hl, hStore] at hClear
  have h := bind_some (q := fun _ => bind (copy (l 5) (l 6) (l 9)) (fun _ => clearWords [l 4, l 5]))
    hBase (bind_some (q := fun _ => clearWords [l 4, l 5]) hRank hClear)
  exact h.mono (by omega)

/-- Compute a numeric label at slot 6 from base, switch pair and wire at slots 0–3. -/
noncomputable def layerWireProgram (l : Fin 10 ↪ K) : Program K Unit :=
  bind (representativeWireProgram (wireRepresentativeIndices.trans l)) fun _ =>
    bind (deletedRankProgram (wireRankIndices.trans l)) (fun _ => writeLayerWireLabel l)

/-- The actual interior address routine preserves the input registers, with generated bound `N`. -/
theorem layerWireProgram_run (l : Fin 10 ↪ K) (S : Store K) (base a b w N : ℕ)
    (hB : base ≤ N) (ha : a ≤ N) (hb : b ≤ N) (hw : w ≤ N)
    (h₀ : S (l 0) = cnt true base) (h₁ : S (l 1) = cnt true a)
    (h₂ : S (l 2) = cnt true b) (h₃ : S (l 3) = cnt true w)
    (he : ∀ i : Fin 10, 4 ≤ i.val → S (l i) = []) :
    Works (layerWireProgram l) (20 * N + 22) S
      (some ((), update S (l 6) (cnt true (layerWireLabel base a b w)))) := by
  let p := wireRepresentativeIndices.trans l
  let q := wireRankIndices.trans l
  let rep := representativeWire a b w
  let rank := retainedWireRank b rep
  let T := update S (l 4) (cnt true rep)
  have ne {i j : Fin 10} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hrep (i : Fin 7) (hi : 3 ≤ i.val) : S (p i) = [] := by
    have h : ∀ i : Fin 7, 3 ≤ i.val → 4 ≤ (wireRepresentativeIndices i).val := by decide
    exact he _ (h i hi)
  have hr := representativeWireProgram_run p S a b w N ha hw h₁ h₂ h₃ hrep
  have hq (i : Fin 6) (hi : 2 ≤ i.val) : T (q i) = [] := by
    have hh : ∀ i : Fin 6, 2 ≤ i.val →
        4 ≤ (wireRankIndices i).val ∧ wireRankIndices i ≠ 4 := by decide
    obtain ⟨hval, hn⟩ := hh i hi
    exact (update_of_ne (ne hn) _ _).trans (he _ hval)
  have hDel := deletedRankProgram_run q T rep b (update_self _ _ _)
    ((update_of_ne (ne (by decide)) _ _).trans h₂) hq
  have hWrite := writeLayerWireLabel_run l S base rep rank h₀ (he 4 (by decide))
    (he 5 (by decide)) (he 6 (by decide)) (he 9 (by decide))
  have h := bind_some (q := fun _ => bind (deletedRankProgram q) (fun _ => writeLayerWireLabel l))
    hr (bind_some (q := fun _ => writeLayerWireLabel l) hDel hWrite)
  refine h.mono ?_
  have he' : rep ≤ N := by dsimp only [rep, representativeWire]; split <;> assumption
  have hRank : rank ≤ rep := by dsimp only [rank, retainedWireRank]; split <;> omega
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
