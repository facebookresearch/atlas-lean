/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Alternating layers for finite Boolean trees -/

@[expose] public section

namespace AlternatingLevels

/-- **Boolean trees with finite fan-in and arbitrary negations.**
A gate lists its children by a finite index. A true gate tag means conjunction and a false
tag disjunction. Empty gates are allowed and have their usual Boolean identities.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.1.1, proof following Lemma 13.2, p. 236,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The starting object here is already a
tree, so sharing need not be removed. -/
inductive Formula where
  | atom (i : Nat)
  | neg (a : Formula)
  | gate (conj : Bool) (k : Nat) (a : Fin k → Formula)

/-- **Alternating layers built in pairs over bottom conjunctions.**
At index zero a signed literal feeds a one-input AND. Each successor places an AND over a
family of OR gates; their inputs are networks of the preceding index. The level budget
at index $d$ is therefore $2d+1$, including the bottom gate and excluding literal inputs. This
is a budget, not a count of realised levels on every branch: the AND may have no OR inputs and an
OR may have no inputs, and such nullary gates end a branch early. Every branch that reaches a
literal ends in a one-input AND.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.1.1, proof following Lemma 13.2, p. 236,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This level-indexed representation makes
the layer order explicit; allowing nullary gates that end a branch above the bottom level is an
extension made here. -/
inductive Network : Nat → Type where
  | bottom (i : Nat) (flip : Bool) : Network 0
  | layer {d : Nat} (k : Nat) (m : Fin k → Nat)
      (a : (i : Fin k) → Fin (m i) → Network d) : Network (d+1)

/-- **Truth of the source tree.**
The input gives a Boolean for each variable index. A negation complements its child;
conjunction and disjunction use all and some children, respectively.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.1.1, proof following Lemma 13.2, p. 236,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These are the ordinary meanings of the
input gates. -/
def value (v : Nat → Bool) : Formula → Bool
  | .atom i => v i
  | .neg a => !(value v a)
  | .gate c k a => if c then decide (∀ i : Fin k, value v (a i) = true)
    else decide (∃ i : Fin k, value v (a i) = true)

/-- **Truth of the level-indexed network.**
A bottom gate returns its signed input. A pair of layers accepts exactly when each group
has at least one true member under the given Boolean valuation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.1.1, proof following Lemma 13.2, p. 236,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These semantics interpret the
alternating target layers. -/
def run (v : Nat → Bool) : {d : Nat} → Network d → Bool
  | _, .bottom i b => if b then !(v i) else v i
  | _, .layer k _ a => decide (∀ i : Fin k, ∃ j, run v (a i j) = true)

/-- **Height certificate for bounded compilation.**
An atom fits every natural budget. Every negation or finite gate consumes one unit from the
budget before checking its children. The condition counts gates, not inputs.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.1.1, proof following Lemma 13.2, p. 236,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The input height is made explicit to
bound the constructed layer count. -/
def Fits : Nat → Formula → Prop
  | _, .atom _ => True
  | 0, _ => False
  | d+1, .neg a => Fits d a
  | d+1, .gate _ _ a => ∀ i, Fits d (a i)

private def pad {d} (a : Network d) : Network (d+1) := .layer 1 (fun _ => 1) (fun _ _ => a)

/-- **Compile a finite tree with a chosen polarity to alternating gate layers.**
A budget $d$ supplies $d$ pairs of layers and a bottom AND. Polarity `true` requests a
complemented output; the polarity travels to the literals. At budget $0$, an atom $i$ becomes the
bottom gate on literal $i$, complemented for polarity `true`. At budget $d+1$, an atom or a
negation is wrapped in a pair of unary gates over its compilation at budget $d$ (a negation flips
the polarity). A gate with $k$ children that acts as a conjunction after the polarity is applied
becomes $k$ groups of one member each, and one that acts as a disjunction becomes one group of
$k$ members; the children are compiled at budget $d$ with the same polarity. Fallback outside
`Fits`: a negation or a gate reached at budget $0$ becomes the bottom gate on the positive
literal $0$, so for instance the empty AND at budget $0$ evaluates to the value of variable $0$,
not to `true`. Correctness is proved only for trees that fit the budget.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.1.1, proof following Lemma 13.2, p. 236,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the normalization;
this compiler selects the padding gates. -/
@[no_expose] def compile : (d : Nat) → Formula → Bool → Network d
  | 0, .atom i, b => .bottom i b
  | 0, _, _ => .bottom 0 false
  | d+1, .atom i, b => pad (compile d (.atom i) b)
  | d+1, .neg a, b => pad (compile d a (!b))
  | d+1, .gate c k a, b => if c != b then
      .layer k (fun _ => 1) (fun i _ => compile d (a i) b)
    else .layer 1 (fun _ => k) (fun _ j => compile d (a j) b)

private theorem pad_ok (v : Nat → Bool) {d} (a : Network d) : run v (pad a) = run v a := by
  simp [run,pad]

/-- **Height-bounded normalization preserves both polarities.**
If a source tree fits budget $d$, its network at index $d$ returns the source value for
positive polarity and its complement for negative polarity, for every assignment. The
output type enforces the same alternating order on all branches, but nullary gates may end a
branch above the bottom level; branches that reach a literal end in a one-input AND. No DAG size
bound is implied.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.1.1, proof following Lemma 13.2, p. 236,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The finite-tree correctness and the
precise $2d+1$ budget are proved here. -/
theorem correct (v : Nat → Bool) (d : Nat) (f : Formula) (b : Bool) (h : Fits d f) :
    run v (compile d f b) = (if b then !(value v f) else value v f) := by
  induction d generalizing f b with
  | zero => cases f <;> simp_all [compile,Fits,run,value]
  | succ d ih =>
    cases f with
    | atom i => rw [compile,pad_ok,ih (.atom i) b (by cases d <;> trivial)]
    | neg a => rw [compile,pad_ok,ih _ _ h]; cases b <;> simp [value]
    | gate c k a =>
      have H (i : Fin k) := ih (a i) b (h i)
      cases c <;> cases b <;> apply Bool.eq_iff_iff.mpr <;> simp_all [compile,run,value]

end AlternatingLevels
