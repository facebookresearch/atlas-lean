/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tree iterations with the equal-level relation

The weak and strong tree iterations of a relational structure, and chain logic with an
abstract sibling logic and MSO on tree levels. The theorem `clone_definable_of_namesElements`
is proved in `MathlibExt.Logic.TreeIterationEqualLevel`, and the definitions `AlphabetSignature`,
`AlphabetInterp`, `LiftUnary`, `NamesElements`, `Sig2`, `Interp2` and `BinaryLabel` are
defined there.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Defs
public import MathlibExt.ModelTheory.TreeIteration
public import MathlibExt.Logic.TreeIterationEqualLevel

/-!
Source: Alex Spelten, Wolfgang Thomas and Sarah Winter, "Trees over infinite structures
and path logics with synchronization", in Proceedings 13th International Workshop on
Verification of Infinite-State Systems (INFINITY 2011), Electronic Proceedings in
Theoretical Computer Science 73, 2011, pp. 20-34, doi:10.4204/EPTCS.73.5, read as
arXiv:1111.3107v1, https://arxiv.org/abs/1111.3107v1, Sections 1-2.

The four tree iterations are the `TreeIteration` symbols (`IterationSymbols`) with
`TreeIteration.realize` (`IterationRealize`). The tree relations (`Child`, `LiftRelation`,
`Clone`, `EqualLevel`) and the quantifier domains (`IsChainSet`, `level`) are the
`TreeIteration` definitions. `ChainFormula` is chain logic with an abstract sibling logic
`L` (`AlphabetLogic`, `sibL`) and MSO on tree levels (`levelAll`), over the strong
iteration with the equal-level relation; the other iterations are its reducts.
-/

@[expose] public section

namespace MathlibExt.Logic.TreeIterationEqualLevelWanted

open TreeIteration

universe u

/-- The alphabet symbols of `sig` as an arity-indexed family, for
`TreeIteration.RelationSymbol`. -/
def AlphabetSymbols (sig : AlphabetSignature) (n : ℕ) : Type :=
  { i : Fin sig.k // sig.ar i = n }

/-- The interpretation of `AlphabetSymbols sig` in `M` induced by `I`. -/
def AlphabetSymbolsInterp {sig : AlphabetSignature} {M : Type u}
    (I : AlphabetInterp sig M) {n : ℕ} (r : AlphabetSymbols sig n)
    (f : Fin n → M) : Prop :=
  match r with
  | ⟨i, h⟩ => I i (fun j => f ⟨j.val, by rw [← h]; exact j.isLt⟩)

/-- The relation symbols of a tree iteration of `sig`: weak or strong (`strong`), without
or with the equal-level relation (`sync`), reusing `TreeIteration.RelationSymbol`. -/
abbrev IterationSymbols (sig : AlphabetSignature) (strong sync : Bool) (n : ℕ) : Type :=
  RelationSymbol (AlphabetSymbols sig) strong sync n

/-- The semantics of a tree iteration of `(M, I)` on finite words, reusing
`TreeIteration.realize`. -/
abbrev IterationRealize {sig : AlphabetSignature} {M : Type u}
    (I : AlphabetInterp sig M) {strong sync : Bool} {n : ℕ}
    (s : IterationSymbols sig strong sync n) (w : Fin n → List M) : Prop :=
  TreeIteration.realize (AlphabetSymbolsInterp I) s w

/-- An abstract alphabet logic `L` over `M`: formulas with `n` free variables and a
satisfaction relation. The source does not define "logic" precisely; first-order logic is
its standard example. -/
structure AlphabetLogic (M : Type u) where
  /-- Formulas with `n` free variables. -/
  Formula : ℕ → Type u
  /-- Satisfaction of a formula under a variable assignment. -/
  Sat : ∀ {n : ℕ}, Formula n → (Fin n → M) → Prop

/-- Chain-logic formulas over a tree iteration, with `L` on siblings and MSO on levels:
`n` free node variables over `List M` and `m` free set variables. The atoms cover the
strong iteration with the equal-level relation (prefix, successor, lifted alphabet
relations, clone, equal level). `sibL z γ σ` evaluates the `L`-formula `γ` on the letters
of the siblings `σ j` of `z`: the nodes `σ j` must be the children `z ++ [a j]`, and `γ`
holds of the letters `a` in `(M, I)`, its bound variables ranging over `M` (one letter
per sibling). `levelAll z φ` quantifies over subsets of the level of `z`. -/
inductive ChainFormula (sig : AlphabetSignature) {M : Type u} (L : AlphabetLogic M) :
    ℕ → ℕ → Type u
  | falsum {n m : ℕ} : ChainFormula sig L n m
  | nodeEq {n m : ℕ} : Fin n → Fin n → ChainFormula sig L n m
  | mem {n m : ℕ} : Fin n → Fin m → ChainFormula sig L n m
  | prefix {n m : ℕ} : Fin n → Fin n → ChainFormula sig L n m
  | child {n m : ℕ} : Fin n → Fin n → ChainFormula sig L n m
  | liftRel {n m : ℕ} : (i : Fin sig.k) → (Fin (sig.ar i) → Fin n) →
      ChainFormula sig L n m
  | clone {n m : ℕ} : Fin n → ChainFormula sig L n m
  | equalLevel {n m : ℕ} : Fin n → Fin n → ChainFormula sig L n m
  | sibL {n m l : ℕ} : Fin n → L.Formula l → (Fin l → Fin n) →
      ChainFormula sig L n m
  | imp {n m : ℕ} : ChainFormula sig L n m → ChainFormula sig L n m →
      ChainFormula sig L n m
  | nodeAll {n m : ℕ} : ChainFormula sig L (n + 1) m → ChainFormula sig L n m
  | chainAll {n m : ℕ} : ChainFormula sig L n (m + 1) → ChainFormula sig L n m
  | levelAll {n m : ℕ} : Fin n → ChainFormula sig L n (m + 1) →
      ChainFormula sig L n m

/-- Tarski semantics of `ChainFormula` in the tree iteration over `(M, I)`: node
quantifiers range over all finite words, chain quantifiers over `IsChainSet`s (subsets of
paths), and level quantifiers over subsets of the level of the given node. -/
def ChainFormula.Holds {sig : AlphabetSignature} {M : Type u} {L : AlphabetLogic M}
    (I : AlphabetInterp sig M) {n m : ℕ} : ChainFormula sig L n m →
      (Fin n → List M) → (Fin m → Set (List M)) → Prop
  | .falsum, _, _ => False
  | .nodeEq a b, v, _ => v a = v b
  | .mem a s, v, V => v a ∈ V s
  | .prefix a b, v, _ => List.IsPrefix (v a) (v b)
  | .child a b, v, _ => Child (v a) (v b)
  | .liftRel i args, v, _ => LiftRelation (I i) (fun j => v (args j))
  | .clone a, v, _ => Clone (v a)
  | .equalLevel a b, v, _ => EqualLevel (v a) (v b)
  | .sibL z γ σ, v, _ =>
      ∃ a : Fin _ → M, (∀ j, v (σ j) = v z ++ [a j]) ∧ L.Sat γ a
  | .imp φ ψ, v, V => φ.Holds I v V → ψ.Holds I v V
  | .nodeAll φ, v, V => ∀ w : List M, φ.Holds I (Fin.cons w v) V
  | .chainAll φ, v, V =>
      ∀ S : Set (List M), IsChainSet S → φ.Holds I v (Fin.cons S V)
  | .levelAll z φ, v, V =>
      ∀ S : Set (List M), S ⊆ level (v z).length → φ.Holds I v (Fin.cons S V)

/-- Chain sentences: formulas with no free node or set variables. -/
abbrev ChainSentence (sig : AlphabetSignature) {M : Type u} (L : AlphabetLogic M) :=
  ChainFormula sig L 0 0

/-- Truth of a chain sentence in the tree iteration over `(M, I)`. -/
def ChainSentence.HoldsClosed {sig : AlphabetSignature} {M : Type u}
    {L : AlphabetLogic M} (I : AlphabetInterp sig M)
    (ψ : ChainSentence sig L) : Prop :=
  ψ.Holds I Fin.elim0 Fin.elim0

/-- The theory of the tree iteration over `(M, I)` in chain logic with `L` on siblings
and MSO on levels: the set of its sentences true in the structure. -/
def Theory (sig : AlphabetSignature) {M : Type u} (I : AlphabetInterp sig M)
    (L : AlphabetLogic M) : Set (ChainSentence sig L) :=
  { ψ | ChainSentence.HoldsClosed I ψ }

end MathlibExt.Logic.TreeIterationEqualLevelWanted
