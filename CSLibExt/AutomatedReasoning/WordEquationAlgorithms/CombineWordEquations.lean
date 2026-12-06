/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations
import Mathlib.Data.List.Infix

/-!
# Combining a finite system of word equations

With two distinct constant letters, a system has exactly the same solutions
as one ordinary word equation, with no new variables. `WordEq.combineSystem`
implements the two-marker construction. Its six passes over the records use
only local list appends, rather than repeatedly copying a growing prefix.

## References

* V. Diekert, *Makanin's Algorithm for Solving Word Equations with Regular Constraints*,
  University of Stuttgart [technical report][diekert] 1998/02, §2.4, Proposition 2.9.
* A. Saarela, [*Hardness Results for Constant-Free Pattern Languages and Word Equations*][saarela],
  ICALP 2020, §2, p. 140:6, notes that the construction takes polynomial time.

[diekert]:
  https://elib.uni-stuttgart.de/server/api/core/bitstreams/3846bd76-7ca9-4e0d-8595-75cc76db3018/content
[saarela]: https://doi.org/10.4230/LIPIcs.ICALP.2020.140
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.StringConstraints.WordEq

variable {α V β ι : Type*}

/-- Emit one chosen word from each record, followed by the same marker word,
in the original record order, then append the given tail. -/
def emitSystemBlock (side : ι → List β) (marker : List β) (rows : List ι) (tail : List β) :
    List β :=
  rows.foldr (fun row acc => side row ++ (marker ++ acc)) tail

/-- Write the first chosen sides delimited by `a`, then the other sides without
markers, then the first sides again delimited by `b`. -/
def combineSystemSide (side other : ι → List β) (a b : β) (rows : List ι) : List β :=
  emitSystemBlock side [a] rows
    (emitSystemBlock other [] rows (emitSystemBlock side [b] rows []))

/-- Replace the records `Lᵢ = Rᵢ` by the single equation
`L₁ a ⋯ Lₖ a R₁ ⋯ Rₖ L₁ b ⋯ Lₖ b = R₁ a ⋯ Rₖ a L₁ ⋯ Lₖ R₁ b ⋯ Rₖ b`.
The original variable type is unchanged. -/
def combineSystem (a b : α) (es : List (WordEq α V)) : WordEq α V :=
  ⟨combineSystemSide WordEq.lhs WordEq.rhs (.inl a) (.inl b) es,
    combineSystemSide WordEq.rhs WordEq.lhs (.inl a) (.inl b) es⟩

private theorem emitSystemBlock_append (f : ι → List β) (m : List β) (es : List ι)
    (s t : List β) :
    emitSystemBlock f m es (s ++ t) = emitSystemBlock f m es s ++ t := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [emitSystemBlock, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [List.append_assoc]

private theorem combineSystemSide_segments (f g : ι → List β) (a b : β) (es : List ι) :
    combineSystemSide f g a b es =
      (emitSystemBlock f [a] es [] ++ emitSystemBlock g [] es []) ++
        emitSystemBlock f [b] es [] := by
  unfold combineSystemSide
  conv_lhs =>
    rw [← List.nil_append (emitSystemBlock f [b] es [])]
    rw [emitSystemBlock_append]
    rw [← List.nil_append (emitSystemBlock g [] es [] ++ emitSystemBlock f [b] es [])]
    rw [emitSystemBlock_append]
  simp only [List.append_assoc]

private theorem emitSystemBlock_length (f : ι → List β) (m : List β) (es : List ι) (t : List β) :
    (emitSystemBlock f m es t).length =
      (es.map fun e => (f e).length).sum + es.length * m.length + t.length := by
  induction es with
  | nil => simp [emitSystemBlock]
  | cons e es ih =>
    simp only [emitSystemBlock, List.foldr_cons] at ih ⊢
    simp only [List.length_append, ih, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem evalWord_emitSystemBlock (σ : V → List α) (f : ι → List (α ⊕ V))
    (m : List (α ⊕ V)) (es : List ι) (t : List (α ⊕ V)) :
    evalWord σ (emitSystemBlock f m es t) =
      emitSystemBlock (fun e => evalWord σ (f e)) (evalWord σ m) es (evalWord σ t) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [emitSystemBlock, List.foldr_cons] at ih ⊢
    simpa only [evalWord, List.flatMap_append] using
      congrArg (fun w => evalWord σ (f e) ++ (evalWord σ m ++ w)) ih

private theorem evalWord_combineSystemSide (σ : V → List α) (f g : ι → List (α ⊕ V))
    (a b : α) (es : List ι) :
    evalWord σ (combineSystemSide f g (.inl a) (.inl b) es) =
      combineSystemSide (fun e => evalWord σ (f e)) (fun e => evalWord σ (g e)) a b es := by
  simp only [combineSystemSide, evalWord_emitSystemBlock]
  rfl

private theorem eq_of_common_prefix {u v w : List β} (hu : u <+: w) (hv : v <+: w)
    (hlen : u.length = v.length) : u = v :=
  (List.prefix_or_prefix_of_prefix hu hv).elim
    (fun h => h.eq_of_length hlen) (fun h => (h.eq_of_length hlen.symm).symm)

private theorem eq_of_common_suffix {u v w : List β} (hu : u <:+ w) (hv : v <:+ w)
    (hlen : u.length = v.length) : u = v :=
  (List.suffix_or_suffix_of_suffix hu hv).elim
    (fun h => h.eq_of_length hlen) (fun h => (h.eq_of_length hlen.symm).symm)

private theorem no_shorter_head {u v p q r s : List β} {a b : β} (hab : a ≠ b)
    (h₁ : u ++ [a] ++ p = v ++ [a] ++ q) (h₂ : u ++ [b] ++ r = v ++ [b] ++ s) :
    ¬u.length < v.length := by
  intro hlt
  have cut (c : β) : (u ++ [c]).length ≤ v.length := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hp₁ : u ++ [a] <+: v := (List.isPrefix_append_of_length (cut a)).mp
    ⟨p, by simpa only [List.append_assoc] using h₁⟩
  have hp₂ : u ++ [b] <+: v := (List.isPrefix_append_of_length (cut b)).mp
    ⟨r, by simpa only [List.append_assoc] using h₂⟩
  have eq := eq_of_common_prefix hp₁ hp₂ (by simp)
  exact hab (List.singleton_inj.mp ((List.append_right_inj u).mp eq))

private theorem head_eq_of_markers {u v p q r s : List β} {a b : β} (hab : a ≠ b)
    (h₁ : u ++ [a] ++ p = v ++ [a] ++ q) (h₂ : u ++ [b] ++ r = v ++ [b] ++ s) :
    u = v := by
  have hlen := Nat.le_antisymm (Nat.le_of_not_gt (no_shorter_head hab h₁.symm h₂.symm))
    (Nat.le_of_not_gt (no_shorter_head hab h₁ h₂))
  have hp : u <+: v := (List.isPrefix_append_of_length hlen.le).mp
    ⟨[a] ++ p, by simpa only [List.append_assoc] using h₁⟩
  exact hp.eq_of_length hlen

private theorem blocks_inj (f g : ι → List β) {a b : β} (hab : a ≠ b) (es : List ι)
    (ha : emitSystemBlock f [a] es [] = emitSystemBlock g [a] es [])
    (hb : emitSystemBlock f [b] es [] = emitSystemBlock g [b] es []) :
    ∀ e ∈ es, f e = g e := by
  induction es with
  | nil => simp
  | cons e es ih =>
    change f e ++ ([a] ++ emitSystemBlock f [a] es []) =
      g e ++ ([a] ++ emitSystemBlock g [a] es []) at ha
    change f e ++ ([b] ++ emitSystemBlock f [b] es []) =
      g e ++ ([b] ++ emitSystemBlock g [b] es []) at hb
    simp only [← List.append_assoc] at ha hb
    have he := head_eq_of_markers hab ha hb
    rw [he] at ha hb
    have ht := ih ((List.append_right_inj (g e ++ [a])).mp ha)
      ((List.append_right_inj (g e ++ [b])).mp hb)
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact he
    · exact ht _ hi

private theorem side_eq_iff (f g : ι → List β) {a b : β} (hab : a ≠ b) (es : List ι) :
    combineSystemSide f g a b es = combineSystemSide g f a b es ↔ ∀ e ∈ es, f e = g e := by
  constructor
  · intro h
    rw [combineSystemSide_segments, combineSystemSide_segments] at h
    have hlen := congrArg List.length h
    simp only [List.length_append, emitSystemBlock_length, List.length_singleton, List.length_nil,
      Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hlen
    have blocksLength (c : β) :
        (emitSystemBlock f [c] es []).length = (emitSystemBlock g [c] es []).length := by
      simp only [emitSystemBlock_length, List.length_singleton, List.length_nil, Nat.mul_one,
        Nat.add_zero]
      omega
    let la := emitSystemBlock f [a] es []
    let ra := emitSystemBlock g [a] es []
    let lm := emitSystemBlock g [] es []
    let rm := emitSystemBlock f [] es []
    let lb := emitSystemBlock f [b] es []
    let rb := emitSystemBlock g [b] es []
    change la ++ lm ++ lb = ra ++ rm ++ rb at h
    have hla := (List.prefix_append la lm).trans (List.prefix_append (la ++ lm) lb)
    have hra : ra <+: la ++ lm ++ lb := by
      rw [h]
      exact (List.prefix_append ra rm).trans (List.prefix_append (ra ++ rm) rb)
    have hrb : rb <:+ la ++ lm ++ lb := h.symm ▸ List.suffix_append (ra ++ rm) rb
    exact blocks_inj f g hab es (eq_of_common_prefix hla hra (blocksLength a))
      (eq_of_common_suffix (List.suffix_append (la ++ lm) lb) hrb (blocksLength b))
  · intro h
    have block (mark : List β) (tail : List β) :
        emitSystemBlock f mark es tail = emitSystemBlock g mark es tail := by
      induction es with
      | nil => rfl
      | cons e es ih =>
        simp only [emitSystemBlock, List.foldr_cons] at ih ⊢
        rw [h _ (by simp), ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]
    simp only [combineSystemSide_segments, block]

/-- If the markers are distinct, the constructed equation is solved by a
substitution exactly when that same substitution solves every input equation. -/
theorem satisfies_combineSystem_iff (σ : V → List α) {a b : α} (hab : a ≠ b)
    (es : List (WordEq α V)) :
    (combineSystem a b es).Satisfies σ ↔ ∀ e ∈ es, e.Satisfies σ := by
  simp only [WordEq.Satisfies, combineSystem, evalWord_combineSystemSide]
  exact side_eq_iff _ _ hab es

/-- Total number of input symbols in the two sides of all equation records. -/
def systemSymbols (es : List (WordEq α V)) : Nat :=
  (es.map fun e => e.lhs.length + e.rhs.length).sum

private theorem systemSymbols_eq (es : List (WordEq α V)) :
    systemSymbols es = (es.map fun e => e.lhs.length).sum + (es.map fun e => e.rhs.length).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [systemSymbols, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The output contains exactly three copies of the input symbols and four
marker letters per input record, including when both sides of a record are empty. -/
theorem combineSystem_symbols (a b : α) (es : List (WordEq α V)) :
    (combineSystem a b es).lhs.length + (combineSystem a b es).rhs.length =
      3 * systemSymbols es + 4 * es.length := by
  simp only [combineSystem, combineSystemSide, emitSystemBlock_length, List.length_singleton,
    List.length_nil, Nat.mul_one, Nat.mul_zero, Nat.add_zero, systemSymbols_eq]
  omega

/-- Instrument the block writer in a token-record model. Count one step per
record visit, one per symbol copied by its two appends, and one at the empty
record list. An existing tail is shared rather than copied. The counter is an
annotation; arithmetic used to maintain it is not part of this cost model. -/
def emitSystemBlockCounted (side : ι → List β) (marker : List β)
    (rows : List ι) (tail : List β) : List β × Nat :=
  rows.foldr (fun row acc =>
    (side row ++ (marker ++ acc.1), 1 + (side row).length + marker.length + acc.2)) (tail, 1)

private theorem emitSystemBlockCounted_eq (side : ι → List β) (marker : List β)
    (rows : List ι) (tail : List β) :
    emitSystemBlockCounted side marker rows tail =
      (emitSystemBlock side marker rows tail, 1 + rows.length +
        (rows.map fun e => (side e).length).sum + rows.length * marker.length) := by
  induction rows with
  | nil => simp [emitSystemBlockCounted, emitSystemBlock]
  | cons e es ih =>
    simp only [emitSystemBlockCounted, emitSystemBlock, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, Prod.mk.injEq,
      true_and]
    omega

/-- The three block writes for one side, annotated with their total cost. -/
def combineSystemSideCounted (side other : ι → List β) (a b : β)
    (rows : List ι) : List β × Nat :=
  let last := emitSystemBlockCounted side [b] rows []
  let middle := emitSystemBlockCounted other [] rows last.1
  let first := emitSystemBlockCounted side [a] rows middle.1
  (first.1, first.2 + middle.2 + last.2)

/-- The two-marker construction with the summed token-record cost of its six
block writes. -/
def combineSystemCounted (a b : α) (es : List (WordEq α V)) : WordEq α V × Nat :=
  let l := combineSystemSideCounted WordEq.lhs WordEq.rhs (.inl a) (.inl b) es
  let r := combineSystemSideCounted WordEq.rhs WordEq.lhs (.inl a) (.inl b) es
  (⟨l.1, r.1⟩, l.2 + r.2)

/-- The annotated writer returns exactly the unannotated equation. Its cost
counts three copies of each input token, four emitted markers and six record
visits per record, plus six stops. Thus it is linear in input symbols and
records in the token-record model (not a bit-level machine encoding). -/
theorem combineSystemCounted_eq (a b : α) (es : List (WordEq α V)) :
    combineSystemCounted a b es =
      (combineSystem a b es, 3 * systemSymbols es + 10 * es.length + 6) := by
  simp only [combineSystemCounted, combineSystemSideCounted, emitSystemBlockCounted_eq,
    combineSystem, combineSystemSide, List.length_nil, List.length_singleton, Nat.mul_one,
    Nat.mul_zero, Nat.add_zero, systemSymbols_eq, Prod.mk.injEq, true_and]
  omega

/-- A linear construction bound in the token-record model, with one unit of
input size for each record as well as each symbol. -/
theorem combineSystemCounted_steps_le (a b : α) (es : List (WordEq α V)) :
    (combineSystemCounted a b es).2 ≤ 10 * (1 + systemSymbols es + es.length) := by
  rw [combineSystemCounted_eq]
  dsimp only
  omega

end Cslib.AutomatedReasoning.StringConstraints.WordEq
