/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fischer–Rabin lower bound for Presburger arithmetic
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.ModelTheory.Semantics

@[expose] public section

namespace Cslib.Logic.FischerRabinWanted

inductive FRFunc : ℕ → Type
  | zero : FRFunc 0
  | one : FRFunc 0
  | add : FRFunc 2

inductive FRRel : ℕ → Type

def FRLang : FirstOrder.Language where
  Functions := FRFunc
  Relations := FRRel

instance : FRLang.Structure ℕ where
  funMap f xs := match f with
    | .zero => 0
    | .one => 1
    | .add => xs 0 + xs 1
  RelMap R _ := nomatch R

def PATheory : FRLang.Theory := {φ | ℕ ⊨ φ}

def encNat (n : ℕ) : List Bool :=
  let bits := (Nat.toDigits 2 n).map (· == '1')
  List.replicate bits.length true ++ [false] ++ bits

def encTerm {n : ℕ} : FRLang.Term (Empty ⊕ Fin n) → List Bool
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => [false, false] ++ encNat (n - 1 - i.val)
  | .func .zero _ => [true, false, false]
  | .func .one _ => [true, false, true]
  | .func .add ts => [true, true] ++ encTerm (ts 0) ++ encTerm (ts 1)

def encFormula {n : ℕ} : FRLang.BoundedFormula Empty n → List Bool
  | .falsum => [false, false]
  | .equal t₁ t₂ => [false, true] ++ encTerm t₁ ++ encTerm t₂
  | .rel R _ => nomatch R
  | .imp φ ψ => [true, false] ++ encFormula φ ++ encFormula ψ
  | .all φ => [true, true] ++ encFormula φ

def encodeSentence : FRLang.Sentence → List Bool := encFormula

def sentenceLength (φ : FRLang.Sentence) : ℕ := (encodeSentence φ).length

def PACodes : Set (List Bool) := {w | ∃ φ : FRLang.Sentence, encodeSentence φ = w ∧ φ ∈ PATheory}

inductive FRDir where
  | left
  | stay
  | right

structure FRTape where
  head : Option Bool
  left : List (Option Bool)
  right : List (Option Bool)

def FRTape.writeMove (t : FRTape) (w : Option Bool) : FRDir → FRTape
  | .stay => { t with head := w }
  | .left => ⟨t.left.head?.getD none, t.left.tail, w :: t.right⟩
  | .right => ⟨t.right.head?.getD none, w :: t.left, t.right.tail⟩

structure FRDetTM where
  n : ℕ
  tr : Fin (n + 1) → Option Bool → Option (Fin (n + 1) × Option Bool × FRDir)
  accept : Fin (n + 1) → Bool

structure FRNTM where
  n : ℕ
  tr : Fin (n + 1) → Option Bool → List (Fin (n + 1) × Option Bool × FRDir)
  accept : Fin (n + 1) → Bool

structure FRCfg (n : ℕ) where
  state : Fin (n + 1)
  tape : FRTape

def initTape (w : List Bool) : FRTape := ⟨w.head?, [], w.tail.map some⟩

def detInit (M : FRDetTM) (w : List Bool) : FRCfg M.n := ⟨0, initTape w⟩

def ndInit (M : FRNTM) (w : List Bool) : FRCfg M.n := ⟨0, initTape w⟩

def detStep (M : FRDetTM) (c : FRCfg M.n) : Option (FRCfg M.n) :=
  match M.tr c.state c.tape.head with
  | none => none
  | some (q, w, d) => some ⟨q, c.tape.writeMove w d⟩

def detRun (M : FRDetTM) (c : FRCfg M.n) : ℕ → Option (FRCfg M.n)
  | 0 => some c
  | k + 1 =>
    match detStep M c with
    | none => none
    | some c' => detRun M c' k

def DetDecides (M : FRDetTM) : Prop :=
  ∀ w : List Bool, ∃ (k : ℕ) (c : FRCfg M.n),
    detRun M (detInit M w) k = some c ∧ detStep M c = none ∧
      (M.accept c.state = true ↔ w ∈ PACodes)

def DetNeedsMoreThan (M : FRDetTM) (φ : FRLang.Sentence) (k : ℕ) : Prop :=
  ∃ c, detRun M (detInit M (encodeSentence φ)) k = some c ∧ (detStep M c).isSome

def ndStep (M : FRNTM) (c : FRCfg M.n) : List (FRCfg M.n) :=
  (M.tr c.state c.tape.head).map fun p => ⟨p.1, c.tape.writeMove p.2.1 p.2.2⟩

def ndRun (M : FRNTM) (c : FRCfg M.n) : ℕ → List (FRCfg M.n)
  | 0 => [c]
  | k + 1 => (ndStep M c).flatMap fun c' => ndRun M c' k

def NdDecides (M : FRNTM) : Prop :=
  ∀ w : List Bool,
    (∃ (K : ℕ) (c : FRCfg M.n),
      c ∈ ndRun M (ndInit M w) K ∧ ndStep M c = [] ∧ M.accept c.state = true) ↔
      w ∈ PACodes

def NdNeedsMoreThan (M : FRNTM) (φ : FRLang.Sentence) (k : ℕ) : Prop :=
  φ ∈ PATheory ∧ ∀ j ≤ k, ∀ c ∈ ndRun M (ndInit M (encodeSentence φ)) j,
    ndStep M c = [] → M.accept c.state = false

/-- **Fischer–Rabin lower bound for Presburger arithmetic.** Let `PATheory` be the set of
sentences in the first-order language with `+` and the constants `0`, `1` that hold in `ℕ`,
with sentences identified with their writings over the fixed binary alphabet (the source's
fixed finite alphabet, binary-coded with variables by innermost de Bruijn index, so the
source's hard sentences keep linear length; the constant-factor recoding is absorbed in `c`).
There is a constant `c > 0` such that every decision procedure for `PATheory` — every
deterministic program `M` with `DetDecides M` (halting with the correct accept/reject answer on
every binary input) and every nondeterministic program `M` with `NdDecides M` (accepting exactly
`PACodes`: an accepting halted computation exists iff the input codes a true sentence), for
single-tape Turing machines on `{0, 1}` (tape cells `Option Bool`, with `none` the blank) — has
a threshold `n₀` such that for every `n > n₀`, some sentence `φ` of binary length `n` needs more
than `2 ^ (2 ^ (c * n))` computation steps: in the deterministic case `DetNeedsMoreThan` (still
running after `k` steps) holds for some `k` above that bound, and in the nondeterministic case the
hard `φ` is true (`φ ∈ PATheory`) and `NdNeedsMoreThan` (no accepting halted computation within `k`
steps, so the shortest accepting computation exceeds `k`) holds for some `k` above that bound,
following the source's Section 2 model where nondeterministic time is the shortest accepting
computation. The deterministic case is Theorem 1 and the nondeterministic case the remark after it.
Source: M. J. Fischer and M. O. Rabin, "Super-exponential complexity of Presburger
arithmetic", MIT Project MAC Technical Memorandum 43, 1974, also in Complexity of Computation,
SIAM-AMS Proceedings 7:27–41, 1974, Section 1, Theorem 1 and the remark after it on
nondeterministic algorithms, and Section 2 on the model of algorithms;
transcription at https://en.wikisource.org/wiki/Index:Super-exponential_Complexity_of_Presburger_Arithmetic_by_Fischer_and_Rabin_(1974)_-_MIT-LCS-TM-043.pdf -/
public theorem_wanted fischer_rabin_presburger : ∃ c : ℝ, 0 < c ∧
    (∀ M : FRDetTM, DetDecides M → ∃ n₀, ∀ n > n₀, ∃ φ : FRLang.Sentence,
      sentenceLength φ = n ∧ ∃ k : ℕ,
        DetNeedsMoreThan M φ k ∧ (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ))) < (k : ℝ)) ∧
    (∀ M : FRNTM, NdDecides M → ∃ n₀, ∀ n > n₀, ∃ φ : FRLang.Sentence,
      sentenceLength φ = n ∧ ∃ k : ℕ,
        NdNeedsMoreThan M φ k ∧ (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ))) < (k : ℝ))

end Cslib.Logic.FischerRabinWanted
