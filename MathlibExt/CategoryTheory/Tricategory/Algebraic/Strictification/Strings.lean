/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Combinatorics.Quiver.Path

/-!
# Composable strings and substring replacement

The string carrier in the Chapter 10 construction is the existing
`Quiver.Path` carrier. A substring is specified by its two boundary objects
and a prefix and suffix; the boundaries remain dependent indices. This
representation permits empty substrings, empty contexts, and replacements
of a different length. It records the three integer positions in
Definition 10.3.1 without replacing equality of cells by equality of lengths.
-/

@[expose] public section

namespace CategoryTheory.Gurski.StringStrictification

universe u v

variable {B : Type u} [Quiver.{v} B]

/-- A composable string, including its unique empty string at each object. -/
abbrev Word (a b : B) := Quiver.Path a b

namespace Word

open Quiver

variable {a b c d e : B}

/-- A source substring together with its unchanged surrounding strings. -/
structure Span (s : Word a b) where
  /-- Initial boundary of the selected substring. -/
  left : B
  /-- Final boundary of the selected substring. -/
  right : B
  /-- The string before the selected substring. -/
  before : Word a left
  /-- The selected substring. -/
  middle : Word left right
  /-- The string after the selected substring. -/
  suffix : Word right b
  /-- The three strings are the original string, in their original order. -/
  reconstruct : before.comp (middle.comp suffix) = s

namespace Span

variable {s : Word a b}

/-- The zero-based lower position of the selected substring. -/
def lower (S : Span s) : Nat := S.before.length

/-- The zero-based upper position, with empty substrings permitted. -/
def upper (S : Span s) : Nat := S.before.length + S.middle.length

/-- The number of arrows strictly after the selected substring. -/
def after (S : Span s) : Nat := S.suffix.length

/-- Both substring endpoints occur in their required order. -/
theorem lower_le_upper (S : Span s) : S.lower ≤ S.upper :=
  Nat.le_add_right _ _

/-- Position accounting includes every arrow of the original string. -/
theorem length_eq (S : Span s) : s.length = S.upper + S.after := by
  have h := congrArg (fun p : Word a b => p.length) S.reconstruct
  calc
    s.length = (S.before.comp (S.middle.comp S.suffix)).length := h.symm
    _ = S.upper + S.after := by simp [upper, after, Path.length_comp, Nat.add_assoc]

/-- A substring never extends beyond the end of the original string. -/
theorem upper_le_length (S : Span s) : S.upper ≤ s.length := by
  rw [S.length_eq]
  exact Nat.le_add_right _ _

/-- Selecting the entire string preserves its literal two boundaries. -/
def whole (s : Word a b) : Span s where
  left := a
  right := b
  before := Path.nil
  middle := s
  suffix := Path.nil
  reconstruct := by simp

/-- A zero-length substring at the initial boundary. -/
def initialEmpty (s : Word a b) : Span s where
  left := a
  right := a
  before := Path.nil
  middle := Path.nil
  suffix := s
  reconstruct := by simp

/-- A zero-length substring at the final boundary. -/
def finalEmpty (s : Word a b) : Span s where
  left := b
  right := b
  before := s
  middle := Path.nil
  suffix := Path.nil
  reconstruct := rfl

/-- An arbitrary dependent prefix, middle and suffix determine a valid span. -/
def ofParts (p : Word a c) (m : Word c d) (q : Word d b) :
    Span (p.comp (m.comp q)) where
  left := c
  right := d
  before := p
  middle := m
  suffix := q
  reconstruct := rfl

/-- Extending a string before a span changes exactly its lower position. -/
def prepend (p : Word c a) (S : Span s) : Span (p.comp s) where
  left := S.left
  right := S.right
  before := p.comp S.before
  middle := S.middle
  suffix := S.suffix
  reconstruct := by rw [Path.comp_assoc, S.reconstruct]

/-- Extending a string after a span keeps both substring positions fixed. -/
def append (S : Span s) (q : Word b c) : Span (s.comp q) where
  left := S.left
  right := S.right
  before := S.before
  middle := S.middle
  suffix := S.suffix.comp q
  reconstruct := by
    simpa only [Path.comp_assoc] using congrArg (fun p : Word a b => p.comp q) S.reconstruct

@[simp] theorem whole_lower (s : Word a b) : (whole s).lower = 0 := rfl

@[simp] theorem whole_upper (s : Word a b) : (whole s).upper = s.length := by
  simp only [upper, whole, Path.length_nil, Nat.zero_add]

@[simp] theorem initialEmpty_upper (s : Word a b) : (initialEmpty s).upper = 0 := rfl

@[simp] theorem finalEmpty_lower (s : Word a b) :
    (finalEmpty s).lower = s.length := rfl

@[simp] theorem finalEmpty_upper (s : Word a b) :
    (finalEmpty s).upper = s.length := by simp [upper, finalEmpty]

@[simp] theorem prepend_lower (p : Word c a) (S : Span s) :
    (S.prepend p).lower = p.length + S.lower := by simp [lower, prepend]

@[simp] theorem prepend_upper (p : Word c a) (S : Span s) :
    (S.prepend p).upper = p.length + S.upper := by
  simp [upper, prepend, Nat.add_assoc]

@[simp] theorem append_lower (S : Span s) (q : Word b c) :
    (S.append q).lower = S.lower := rfl

@[simp] theorem append_upper (S : Span s) (q : Word b c) :
    (S.append q).upper = S.upper := rfl

end Span

/-- A substring replacement retains the actual boundary objects and contexts. -/
structure Replacement (s t : Word a b) where
  /-- The common initial boundary of the selected source and target substrings. -/
  left : B
  /-- The common final boundary of those substrings. -/
  right : B
  /-- The common prefix. -/
  before : Word a left
  /-- The selected source substring. -/
  source : Word left right
  /-- The selected target substring. -/
  target : Word left right
  /-- The common suffix. -/
  suffix : Word right b
  /-- Literal reconstruction of the source string. -/
  source_eq : before.comp (source.comp suffix) = s
  /-- Literal reconstruction of the target string. -/
  target_eq : before.comp (target.comp suffix) = t

namespace Replacement

variable {s t : Word a b}

/-- The unchanged prefix length is Gurski's common `k`. -/
def lower (R : Replacement s t) : Nat := R.before.length

/-- The source upper position is Gurski's `l₁`. -/
def sourceUpper (R : Replacement s t) : Nat := R.before.length + R.source.length

/-- The target upper position is Gurski's `l₂`. -/
def targetUpper (R : Replacement s t) : Nat := R.before.length + R.target.length

theorem lower_le_sourceUpper (R : Replacement s t) : R.lower ≤ R.sourceUpper :=
  Nat.le_add_right _ _

theorem lower_le_targetUpper (R : Replacement s t) : R.lower ≤ R.targetUpper :=
  Nat.le_add_right _ _

/-- The source and target lengths differ only within the selected substrings. -/
theorem length_balance (R : Replacement s t) :
    s.length + R.target.length = t.length + R.source.length := by
  have hs := congrArg (fun p : Word a b => p.length) R.source_eq
  have ht := congrArg (fun p : Word a b => p.length) R.target_eq
  rw [← hs, ← ht]
  simp only [Path.length_comp]
  simp only [Nat.add_comm, Nat.add_left_comm]

/-- The source span uses exactly the source reconstruction. -/
def sourceSpan (R : Replacement s t) : Span s :=
  ⟨R.left, R.right, R.before, R.source, R.suffix, R.source_eq⟩

/-- The target span uses exactly the target reconstruction. -/
def targetSpan (R : Replacement s t) : Span t :=
  ⟨R.left, R.right, R.before, R.target, R.suffix, R.target_eq⟩

/-- Reversing a replacement changes neither common context. -/
def reverse (R : Replacement s t) : Replacement t s :=
  ⟨R.left, R.right, R.before, R.target, R.source, R.suffix, R.target_eq, R.source_eq⟩

@[simp] theorem reverse_reverse (R : Replacement s t) : R.reverse.reverse = R := by
  cases R
  rfl

/-- Replacing the entire string is permitted even when either word is empty. -/
def whole (s t : Word a b) : Replacement s t where
  left := a
  right := b
  before := Path.nil
  source := s
  target := t
  suffix := Path.nil
  source_eq := by simp
  target_eq := by simp

/-- Insert a new common prefix and shift both upper positions. -/
def prepend (p : Word c a) (R : Replacement s t) :
    Replacement (p.comp s) (p.comp t) where
  left := R.left
  right := R.right
  before := p.comp R.before
  source := R.source
  target := R.target
  suffix := R.suffix
  source_eq := by rw [Path.comp_assoc, R.source_eq]
  target_eq := by rw [Path.comp_assoc, R.target_eq]

/-- Insert a new common suffix and keep all three substring positions fixed. -/
def append (R : Replacement s t) (q : Word b c) :
    Replacement (s.comp q) (t.comp q) where
  left := R.left
  right := R.right
  before := R.before
  source := R.source
  target := R.target
  suffix := R.suffix.comp q
  source_eq := by
    simpa only [Path.comp_assoc] using congrArg (fun p : Word a b => p.comp q) R.source_eq
  target_eq := by
    simpa only [Path.comp_assoc] using congrArg (fun p : Word a b => p.comp q) R.target_eq

@[simp] theorem prepend_lower (p : Word c a) (R : Replacement s t) :
    (R.prepend p).lower = p.length + R.lower := by simp [lower, prepend]

@[simp] theorem prepend_sourceUpper (p : Word c a) (R : Replacement s t) :
    (R.prepend p).sourceUpper = p.length + R.sourceUpper := by
  simp [sourceUpper, prepend, Nat.add_assoc]

@[simp] theorem prepend_targetUpper (p : Word c a) (R : Replacement s t) :
    (R.prepend p).targetUpper = p.length + R.targetUpper := by
  simp [targetUpper, prepend, Nat.add_assoc]

@[simp] theorem append_lower (R : Replacement s t) (q : Word b c) :
    (R.append q).lower = R.lower := rfl

@[simp] theorem append_sourceUpper (R : Replacement s t) (q : Word b c) :
    (R.append q).sourceUpper = R.sourceUpper := rfl

@[simp] theorem append_targetUpper (R : Replacement s t) (q : Word b c) :
    (R.append q).targetUpper = R.targetUpper := rfl

end Replacement

end Word

end CategoryTheory.Gurski.StringStrictification

#print axioms CategoryTheory.Gurski.StringStrictification.Word.Span.length_eq
#print axioms CategoryTheory.Gurski.StringStrictification.Word.Replacement.length_balance
