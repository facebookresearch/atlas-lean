/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.ChomskyNormalForm
import CSLibExt.Computability.Languages.ContextFree.Yields
import Mathlib.Data.ZMod.Basic

/-! # The paired-zero example of Chomsky normalization -/

@[expose] public section

namespace PairedZeroCNF

open Cslib.Language

local notation "N" => Symbol.nonterminal
local notation "Z" => Symbol.terminal false

/-- **The nullable two-variable source grammar.**
Over the alphabet of bits, start at $A$ and use $A\to BAB\mid B\mid\varepsilon$ and
$B\to 00\mid\varepsilon$. Here $A,B$ have indices zero and one, and false represents the
terminal zero. Either occurrence of $B$ can vanish independently.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.4.1, p. 109, displays this input to the conversion of Theorem 3.4.2.
Here productions are stored as a finite set of native context-free rules. -/
abbrev original : ContextFreeGrammar Bool where
  NT := Fin 2
  initial := 0
  rules := {⟨0,[N 1,N 0,N 1]⟩, ⟨0,[N 1]⟩, ⟨0,[]⟩, ⟨1,[Z,Z]⟩, ⟨1,[]⟩}

/-- **The normalized grammar with separate local terminal wrappers.**
With indices $0,1,2$ for $S,A,B$, $3,4$ for the two binarization variables, and $5,6,7$ for
three separate zero-producing variables, start at $S$. Only $S$ can erase. Separate wrappers
are retained for the three old double-zero productions, even though they emit the same bit.
The alphabet remains binary and there is no production for the terminal one.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.4.1, p. 111, final displayed grammar after Steps 4 and 5. We keep all eight
nonterminals, rather than simplifying to a different grammar with the same language. -/
abbrev normalized : ContextFreeGrammar Bool where
  NT := Fin 8
  initial := 0
  rules := {⟨0,[]⟩, ⟨0,[N 2,N 2]⟩, ⟨0,[N 1,N 2]⟩, ⟨0,[N 2,N 1]⟩,
    ⟨0,[N 2,N 3]⟩, ⟨0,[N 5,N 5]⟩,
    ⟨1,[N 2,N 2]⟩, ⟨1,[N 1,N 2]⟩, ⟨1,[N 2,N 1]⟩, ⟨1,[N 2,N 4]⟩, ⟨1,[N 6,N 6]⟩,
    ⟨2,[N 7,N 7]⟩, ⟨3,[N 1,N 2]⟩, ⟨4,[N 1,N 2]⟩, ⟨5,[Z]⟩, ⟨6,[Z]⟩, ⟨7,[Z]⟩}

private abbrev Word (k : ℕ) := List.replicate (2*k) false

-- This additive invariant checks arbitrary left/right rewrite contexts, not only a single
-- derivation order: the parity of the eventual length and the number of terminal ones.
private def weight {α : Type} (v : α → ZMod 2) : Symbol Bool α → ZMod 2 × ℕ
  | .terminal b => (1, if b then 1 else 0)
  | .nonterminal a => (v a, 0)

private def total {α : Type} (v : α → ZMod 2) (u : List (Symbol Bool α)) := (u.map (weight v)).sum

private theorem total_append {α : Type} (v : α → ZMod 2) (u w : List (Symbol Bool α)) :
    total v (u ++ w) = total v u + total v w := by simp [total]

private theorem total_terminals {α : Type} (v : α → ZMod 2) (w : List Bool) :
    total v (w.map Symbol.terminal) = ((w.length : ZMod 2), w.count true) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change weight v (.terminal b) + total v (w.map Symbol.terminal) = _
    rw [ih]
    cases b <;> apply Prod.ext <;> simp [weight, add_comm]

private theorem sound (g : ContextFreeGrammar Bool) (v : g.NT → ZMod 2) (h₀ : v g.initial = 0)
    (h : ∀ r ∈ g.rules, total v [N r.input] = total v r.output) {w : List Bool}
    (hw : w ∈ g.language) : ∃ k, w = Word k := by
  have step {u z} (hs : g.Produces u z) : total v u = total v z := by
    obtain ⟨r,hr,hrew⟩ := hs
    obtain ⟨p,q,rfl,rfl⟩ := hrew.exists_parts
    simp only [total_append, h r hr]
  have hd := (g.mem_language_iff w).mp hw
  have same {u z} (hd : g.Derives u z) : total v u = total v z := by
    induction hd with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (step hs)
  have eq := same hd
  rw [total_terminals] at eq
  have hp : (w.length : ZMod 2) = 0 := by simpa [total,weight,h₀] using (congrArg Prod.fst eq).symm
  have hn : w.count true = 0 := by simpa [total,weight] using (congrArg Prod.snd eq).symm
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hp
  refine ⟨k, List.eq_replicate_iff.mpr ⟨hk, ?_⟩⟩
  intro b hb
  cases b with
  | false => rfl
  | true => exact ((List.count_eq_zero.mp hn) hb).elim

private theorem orig_sound {w : List Bool} (hw : w ∈ original.language) : ∃ k, w = Word k :=
  sound original (fun _ => 0) rfl (by decide) hw

private theorem norm_sound {w : List Bool} (hw : w ∈ normalized.language) : ∃ k, w = Word k :=
  sound normalized (fun i => if 5 ≤ i.val then 1 else 0) rfl (by decide) hw

private theorem useRule {g : ContextFreeGrammar Bool} (i : g.NT) (out : List (Symbol Bool g.NT))
    (hr : (⟨i, out⟩ : ContextFreeRule Bool g.NT) ∈ g.rules) {w : List Bool} (hy : Yields g out w) :
    Yields g [N i] w := yields_of_rule hr hy

private theorem grow (k : ℕ) : Word (k+1) = [false,false] ++ Word k := by
  unfold Word
  rw [show 2*(k+1) = 2 + 2*k by omega, List.replicate_add]
  rfl

private theorem orig_all (k : ℕ) : Yields original [N 0] (Word k) := by
  induction k with
  | zero => exact useRule (g := original) 0 [] (by decide) .nil
  | succ k ih =>
    have left : Yields original [N 1] [false,false] :=
      useRule (g := original) 1 [Z,Z] (by decide) (.terminal _ (.terminal _ .nil))
    have right : Yields original [N 1] [] := useRule (g := original) 1 [] (by decide) .nil
    rw [grow]
    apply useRule (g := original) 0 [N 1,N 0,N 1] (by decide)
    simpa using left.append (ih.append right)

private theorem pairRule (lhs rhs : normalized.NT)
    (h : (⟨lhs, [N rhs, N rhs]⟩ : ContextFreeRule Bool normalized.NT) ∈ normalized.rules)
    (h' : (⟨rhs, [Z]⟩ : ContextFreeRule Bool normalized.NT) ∈ normalized.rules) :
    Yields normalized [N lhs] [false,false] := by
  have hz : Yields normalized [N rhs] [false] :=
    useRule (g := normalized) rhs [Z] h' (.terminal _ .nil)
  exact useRule (g := normalized) lhs _ h (hz.append hz)

private theorem norm_positive (k : ℕ) : Yields normalized [N 1] (Word (k+1)) := by
  induction k with
  | zero => exact pairRule 1 6 (by decide) (by decide)
  | succ k ih =>
    rw [grow (k+1)]
    exact useRule (g := normalized) 1 [N 2,N 1] (by decide)
      ((pairRule 2 7 (by decide) (by decide)).append ih)

private theorem norm_all (k : ℕ) : Yields normalized [N 0] (Word k) := by
  cases k with
  | zero => exact useRule (g := normalized) 0 [] (by decide) .nil
  | succ k =>
    cases k with
    | zero => exact pairRule 0 5 (by decide) (by decide)
    | succ k =>
      rw [grow (k+1)]
      exact useRule (g := normalized) 0 [N 2,N 1] (by decide)
        ((pairRule 2 7 (by decide) (by decide)).append (norm_positive k))

/-- **The displayed conversion preserves exactly the even strings of zeros.**
A finite binary word is generated by the original grammar precisely when it consists of $2k$
zeros for some natural number $k$. The final eight-variable grammar generates exactly the same
words, including the empty word. Its productions satisfy Chomsky normal form: two nonterminals,
a single terminal, or the start variable producing the empty word. The new start never occurs
on a right-hand side. No uniqueness of parses is asserted.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.4.1, pp. 109–111, works out the conversion of Theorem 3.4.2 and displays
the resulting normal form. Here the two endpoint languages are identified by an explicit common
word characterization; equality after each intermediate editing operation is not asserted. -/
theorem conversion_correct :
    original.language = {w | ∃ k : ℕ, w = List.replicate (2*k) false} ∧
    normalized.language = original.language ∧ IsChomskyNormalForm normalized ∧
    ∀ r ∈ normalized.rules, N normalized.initial ∉ r.output := by
  have ho (w : List Bool) : w ∈ original.language ↔ ∃ k, w = Word k :=
    ⟨orig_sound, fun ⟨k,h⟩ => h ▸ mem_language_iff_yields.mpr (orig_all k)⟩
  have hs (w : List Bool) : w ∈ normalized.language ↔ ∃ k, w = Word k :=
    ⟨norm_sound, fun ⟨k,h⟩ => h ▸ mem_language_iff_yields.mpr (norm_all k)⟩
  have hstart : ∀ r ∈ normalized.rules, N normalized.initial ∉ r.output := by decide
  refine ⟨Language.ext ho, Language.ext fun w => (hs w).trans (ho w).symm, ⟨?_, Or.inl hstart⟩,
    hstart⟩
  decide

end PairedZeroCNF
