/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.LengthMinimalWordSolutions
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Logic.Relation

/-!
# Recompression of word equations

The algorithm object is a solution-guided nondeterministic transition machine.
Its states record the guesses through a normalized nonerasing substitution.
The original alphabet and variable type are finite.
Numbered fresh symbols have chronological, acyclic productions;
the evaluated residual left side is the start word of their straight-line
interpretation. The defining contract fixes the operations, phase recurrence,
terminal check, and interpretation of every finite run.

Source: Artur Jeż, *Recompression: a simple and powerful technique for word
equations*, [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), Definition 1
and Algorithms 1–7, Sections 2–3; J. ACM 63(1), Article 4 (2016),
[doi:10.1145/2743014](https://doi.org/10.1145/2743014).
See also *Word Equations in Nondeterministic Linear Space*, ICALP 2017,
[doi:10.4230/LIPIcs.ICALP.2017.95](https://doi.org/10.4230/LIPIcs.ICALP.2017.95), §2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted

abbrev Letter (α : Type*) := α ⊕ ℕ

/-- A positive factor at a specified position in the evaluated word. -/
def Occurrence {α V : Type*} (σ : V → List α) (w : List (α ⊕ V))
    (u : List α) (p : ℕ) : Prop :=
  u ≠ [] ∧ u <+: (evalWord σ w).drop p

def Explicit {α V : Type*} (σ : V → List α) (w : List (α ⊕ V))
    (u : List α) (p : ℕ) : Prop :=
  Occurrence σ w u p ∧ ∃ i, u.map Sum.inl <+: w.drop i ∧
    p = (evalWord σ (w.take i)).length

def Implicit {α V : Type*} (σ : V → List α) (w : List (α ⊕ V))
    (u : List α) (p : ℕ) : Prop :=
  Occurrence σ w u p ∧ ∃ i v k, w[i]? = some (Sum.inr v) ∧
    u <+: (σ v).drop k ∧ p = (evalWord σ (w.take i)).length + k

def Crossing {α V : Type*} (σ : V → List α) (w : List (α ⊕ V))
    (u : List α) (p : ℕ) : Prop :=
  Occurrence σ w u p ∧ ¬ Explicit σ w u p ∧ ¬ Implicit σ w u p

def CrossingFactor {α V : Type*} (e : WordEq α V) (σ : V → List α)
    (u : List α) : Prop :=
  ∃ p, Crossing σ e.lhs u p ∨ Crossing σ e.rhs u p

def CrossingPair {α V : Type*} (e : WordEq α V) (σ : V → List α)
    (a b : α) : Prop := a ≠ b ∧ CrossingFactor e σ [a, b]

def CrossingBlock {α V : Type*} (e : WordEq α V) (σ : V → List α)
    (a : α) : Prop := CrossingFactor e σ [a, a]

def MaximalBlock {α V : Type*} (σ : V → List α) (w : List (α ⊕ V))
    (a : α) (p l : ℕ) : Prop :=
  0 < l ∧ Occurrence σ w (List.replicate l a) p ∧
    (p = 0 ∨ (evalWord σ w)[p - 1]? ≠ some a) ∧
    (evalWord σ w)[p + l]? ≠ some a

def Fresh {α V : Type*} (e : WordEq α V) (a : α) : Prop :=
  Sum.inl a ∉ e.lhs ++ e.rhs

/-- A state of the recompression machine: the current equation over the original letters and the
numbered fresh letters, the current substitution, and the list of productions, where production
number `i` defines the fresh letter $\mathrm{Sum.inr}\ i$. -/
structure State (α V : Type*) where
  equation : WordEq (Letter α) V
  subst : V → List (Letter α)
  rules : List (List (Letter α))

def Earlier {α : Type*} (n : ℕ) : Letter α → Prop
  | .inl _ => True
  | .inr i => i < n

def Valid {α V : Type*} (s : State α V) : Prop :=
  s.equation.NonerasingSolution s.subst ∧
    (∀ a, Sum.inl a ∈ s.equation.lhs ++ s.equation.rhs → Earlier s.rules.length a) ∧
    (∀ v a, a ∈ s.subst v → Earlier s.rules.length a) ∧
    (∀ i r, s.rules[i]? = some r → 2 ≤ r.length ∧ ∀ a ∈ r, Earlier i a)

def Initial {α V : Type*} (e : WordEq α V) (σ : V → List α) : State α V :=
  ⟨⟨e.lhs.map (Sum.map Sum.inl id), e.rhs.map (Sum.map Sum.inl id)⟩,
    fun v => (σ v).map Sum.inl, []⟩

def Expansions {α : Type*} (rules : List (List (Letter α))) : List (List α) :=
  rules.foldl (fun ws r => ws ++
    [r.flatMap (Sum.elim (fun a => [a]) (fun i => ws[i]?.getD []))]) []

def Decode {α : Type*} (rules : List (List (Letter α))) (w : List (Letter α)) :
    List α :=
  w.flatMap (Sum.elim (fun a => [a]) (fun i => (Expansions rules)[i]?.getD []))

/-- An exposed prefix, residual variable image, and exposed suffix. -/
abbrev View (α : Type*) := List α × List α × List α

def CutView {α : Type*} [DecidableEq α] (w : List α) : View α :=
  match w.head? with
  | none => ([], [], [])
  | some a =>
    let p := w.takeWhile (· == a)
    let rest := w.drop p.length
    let q := match rest.getLast? with
      | none => []
      | some b => (rest.reverse.takeWhile (· == b)).reverse
    (p, rest.take (rest.length - q.length), q)

def PopView {α : Type*} [DecidableEq α] (L R : Finset α) (w : List α) : View α :=
  let p := match w.head? with
    | some b => if b ∈ R then [b] else []
    | none => []
  let rest := w.drop p.length
  let q := match rest.getLast? with
    | some a => if a ∈ L then [a] else []
    | none => []
  (p, rest.take (rest.length - q.length), q)

def Expose {α V : Type*} (s : State α V) (f : V → View (Letter α)) : State α V :=
  let word := fun w => w.flatMap (Sum.elim (fun a => [Sum.inl a]) (fun v =>
    (f v).1.map Sum.inl ++
      (if (f v).2.1.isEmpty then [] else [Sum.inr v]) ++ (f v).2.2.map Sum.inl))
  ⟨⟨word s.equation.lhs, word s.equation.rhs⟩, fun v => (f v).2.1, s.rules⟩

def Cut {α V : Type*} [DecidableEq α] (s : State α V) : State α V :=
  Expose s (fun v => CutView (s.subst v))

def Pop {α V : Type*} [DecidableEq α] (L R : Finset (Letter α))
    (s : State α V) : State α V := Expose s (fun v => PopView L R (s.subst v))

/-- Scan a syntactic word from left to right, replacing each occurrence of a word of `table` (the
first match in table order) by the fresh letter $\mathrm{Sum.inr}(\mathit{offset}+i)$, where `i` is
the index of that word in `table`; replacement symbols are never scanned again, and the
natural-number argument bounds the number of steps. -/
def PairScan {α V : Type*} [DecidableEq α] [DecidableEq V]
    (table : List (List (Letter α))) (offset : ℕ) :
    ℕ → List (Letter α ⊕ V) → List (Letter α ⊕ V)
  | 0, w => w
  | _ + 1, [] => []
  | fuel + 1, x :: xs =>
    match table.findIdx? (fun r => (r.map Sum.inl).isPrefixOf (x :: xs)) with
    | some i => Sum.inl (Sum.inr (offset + i)) ::
        PairScan table offset fuel ((x :: xs).drop (table[i]?.getD []).length)
    | none => x :: PairScan table offset fuel xs

/-- The letter and length of each maximal run of at least two equal letters in a syntactic word,
from left to right; variables separate runs, and the natural-number argument bounds the number of
steps. -/
def BlockKeys {α V : Type*} [DecidableEq α] [DecidableEq V] :
    ℕ → List (Letter α ⊕ V) → List (Letter α × ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, Sum.inr _ :: xs => BlockKeys fuel xs
  | fuel + 1, Sum.inl a :: xs =>
    let same := xs.takeWhile (· == Sum.inl a)
    let rest := xs.drop same.length
    (if same.isEmpty then [] else [(a, same.length + 1)]) ++ BlockKeys fuel rest

def BlockScan {α V : Type*} [DecidableEq α] [DecidableEq V]
    (keys : List (Letter α × ℕ)) (offset : ℕ) :
    ℕ → List (Letter α ⊕ V) → List (Letter α ⊕ V)
  | 0, w => w
  | _ + 1, [] => []
  | fuel + 1, Sum.inr v :: xs => Sum.inr v :: BlockScan keys offset fuel xs
  | fuel + 1, Sum.inl a :: xs =>
    let same := xs.takeWhile (· == Sum.inl a)
    let rest := xs.drop same.length
    let head := match keys.findIdx? (· == (a, same.length + 1)) with
      | some i => [Sum.inl (Sum.inr (offset + i))]
      | none => Sum.inl a :: same
    head ++ BlockScan keys offset fuel rest

def Compress {α V : Type*} (s : State α V) (table : List (List (Letter α)))
    (f : List (Letter α ⊕ V) → List (Letter α ⊕ V)) : State α V :=
  ⟨⟨f s.equation.lhs, f s.equation.rhs⟩,
    fun v => (f ((s.subst v).map Sum.inl)).filterMap (Sum.elim some (fun _ => none)),
    s.rules ++ table⟩

def PairComp {α V : Type*} [DecidableEq α] [DecidableEq V]
    (a b : Letter α) (s : State α V) : State α V :=
  Compress s [[a, b]] (fun w => PairScan [[a, b]] s.rules.length w.length w)

noncomputable def Keys {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]
    (s : State α V) : List (Letter α × ℕ) :=
  (BlockKeys s.equation.lhs.length s.equation.lhs ++
    BlockKeys s.equation.rhs.length s.equation.rhs ++
    (Finset.univ.toList.flatMap (fun v =>
      BlockKeys (V := V) (s.subst v).length ((s.subst v).map Sum.inl)))).dedup

noncomputable def BlockComp {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]
    (s : State α V) : State α V :=
  Compress s ((Keys s).map (fun k => List.replicate k.2 k.1))
    (fun w => BlockScan (Keys s) s.rules.length w.length w)

def Alphabet {α V : Type*} [DecidableEq α] (e : WordEq (Letter α) V) :
    Finset (Letter α) :=
  ((e.lhs ++ e.rhs).filterMap (Sum.elim some (fun _ => none))).toFinset

noncomputable def PairTable {α : Type*} (L R : Finset (Letter α)) : List (List (Letter α)) :=
  L.toList.flatMap (fun a => R.toList.map (fun b => [a, b]))

noncomputable def Pairs {α V : Type*} [DecidableEq α] [DecidableEq V]
    (L R : Finset (Letter α)) (s : State α V) : State α V :=
  Compress s (PairTable L R)
    (fun w => PairScan (PairTable L R) s.rules.length w.length w)

noncomputable def Round {α V : Type*} [DecidableEq α] [DecidableEq V]
    (Γ L : Finset (Letter α)) (s : State α V) : State α V :=
  Pairs L (Γ \ L) (Pop L (Γ \ L) s)

/-- One phase of recompression from `s` to `t`: cut prefixes and suffixes and compress blocks, take
the alphabet `Γ` of the resulting equation, then twice choose $L \subseteq \Gamma$, pop with the
partition $(L, \Gamma \setminus L)$ and compress every pair of $L \times (\Gamma \setminus L)$. Both
partitions use the alphabet computed after block compression. -/
def Phase {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]
    (s t : State α V) : Prop :=
  let b := BlockComp (Cut s)
  let Γ := Alphabet b.equation
  ∃ L₁ L₂ : Finset (Letter α), L₁ ⊆ Γ ∧ L₂ ⊆ Γ ∧
    t = Round Γ L₂ (Round Γ L₁ b)

def Terminal {α V : Type*} (e : WordEq α V) : Prop :=
  e.lhs.length ≤ 1 ∧ e.rhs.length ≤ 1

def TerminalSat {α V : Type*} [DecidableEq α] (e : WordEq α V) : Bool :=
  match e.lhs, e.rhs with
  | [], [] => true
  | [Sum.inl a], [Sum.inl b] => decide (a = b)
  | [Sum.inr _], [_] => true
  | [_], [Sum.inr _] => true
  | _, _ => false

def Run {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]
    (s t : State α V) : Prop :=
  Relation.ReflTransGen (fun s t : State α V =>
    ¬ Terminal s.equation ∧ Phase s t) s t

/-- The transition machine together with its defining operation and interpretation contracts. -/
structure Procedure (α V : Type*) [DecidableEq α] [DecidableEq V] [Fintype V] where
  next : State α V → State α V → Prop
  next_iff : ∀ s t, next s t ↔ ¬ Terminal s.equation ∧ Phase s t
  accepts : State α V → Bool
  accepts_eq : ∀ s, accepts s =
    if s.equation.lhs.length ≤ 1 ∧ s.equation.rhs.length ≤ 1 then
      TerminalSat s.equation else false
  interpret : State α V → List α
  interpret_eq : ∀ s, interpret s = Decode s.rules (evalWord s.subst s.equation.lhs)
  cut_blocks : ∀ s : State α V, Valid s →
    Valid (Cut s) ∧ ∀ a, ¬ CrossingBlock (Cut s).equation (Cut s).subst a
  pop_pairs : ∀ (s : State α V) (L R : Finset (Letter α)), Valid s → Disjoint L R →
    Valid (Pop L R s) ∧ ∀ a ∈ L, ∀ b ∈ R,
      ¬ CrossingPair (Pop L R s).equation (Pop L R s).subst a b
  pair_effect : ∀ (s : State α V) (a b : Letter α), Valid s →
    Earlier s.rules.length a → Earlier s.rules.length b → a ≠ b →
    ¬ CrossingPair s.equation s.subst a b →
    Fresh s.equation (Sum.inr s.rules.length) ∧ Valid (PairComp a b s) ∧
      ∀ w ∈ [s.equation.lhs, s.equation.rhs],
        evalWord (PairComp a b s).subst
          (PairScan [[a, b]] s.rules.length w.length w) =
        (PairScan (V := V) [[a, b]] s.rules.length (evalWord s.subst w).length
          ((evalWord s.subst w).map Sum.inl)).filterMap (Sum.elim some (fun _ => none))
  block_effect : ∀ s : State α V, Valid s →
    (∀ a, ¬ CrossingBlock s.equation s.subst a) →
    Valid (BlockComp s) ∧
      (∀ i, i < (Keys s).length → Fresh s.equation (Sum.inr (s.rules.length + i))) ∧
      ∀ w ∈ [s.equation.lhs, s.equation.rhs],
        evalWord (BlockComp s).subst (BlockScan (Keys s) s.rules.length w.length w) =
        (BlockScan (V := V) (Keys s) s.rules.length (evalWord s.subst w).length
          ((evalWord s.subst w).map Sum.inl)).filterMap (Sum.elim some (fun _ => none))
  run_interpretation : ∀ s t : State α V, Valid s →
    Relation.ReflTransGen next s t → Valid t ∧ interpret t = interpret s

/-- Recompression: the solution-guided nondeterministic machine with cutting,
block compression, and two partition/popping/pair-compression rounds per phase,
the direct residual check, and chronological straight-line interpretation.
The defining equations fix its transitions rather than merely describing
correct outputs. The input convention is a normalized nonerasing solution;
no length-minimality hypothesis or complexity bound is imposed.
Source: Jeż, arXiv:1203.3705v3, Definition 1 and Algorithms 1–7, §§2–3;
Jeż, ICALP 2017, §2. -/
def_wanted recompression {α V : Type*} [Fintype α]
    [DecidableEq α] [Fintype V] [DecidableEq V] : Procedure α V

end Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted
