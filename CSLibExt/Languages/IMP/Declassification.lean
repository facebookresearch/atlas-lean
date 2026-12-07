/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.Syntax

/-!
# Declassification annotations for IMP

An annotated program is an ordinary IMP command with marks at expression occurrences in its
syntax tree. Each mark carries a path to the expression it declassifies, including occurrences
inside arithmetic, guards and branches. Erasure retains the original IMP command, so the
annotations need no new semantics. The syntax allows multiple marks, including nested marks,
and does not assign target levels to marks.

## References

* Andrei Sabelfeld and Andrew C. Myers, “A Model for Delimited Information Release”,
  *Software Security — Theories and Systems*, LNCS 3233, pp. 174–191, 2004, §2
  (declassification expressions and erasure).
  <https://www.cse.chalmers.se/~andrei/sabelfeld-myers-isss03.pdf>
-/

public section

namespace Cslib.IMP

/-- **Arithmetic release sites.** `AExp.ReleaseSite a e` specifies an occurrence of the
arithmetic expression `e` in `a`: at the root, or at a site in a child of addition, subtraction
or multiplication. -/
inductive AExp.ReleaseSite : AExp → AExp → Type where
  | here {e} : ReleaseSite e e
  | addLeft {a b e} : ReleaseSite a e → ReleaseSite (.add a b) e
  | addRight {a b e} : ReleaseSite b e → ReleaseSite (.add a b) e
  | subLeft {a b e} : ReleaseSite a e → ReleaseSite (.sub a b) e
  | subRight {a b e} : ReleaseSite b e → ReleaseSite (.sub a b) e
  | mulLeft {a b e} : ReleaseSite a e → ReleaseSite (.mul a b) e
  | mulRight {a b e} : ReleaseSite b e → ReleaseSite (.mul a b) e

/-- **Release sites in Boolean expressions.** `BExp.ReleaseSite b e` specifies an occurrence in
`b` of the arithmetic expression in `e = .inl a` or the Boolean expression in `e = .inr b'`.
A site can be the root, be in the arithmetic arguments of a comparison, or descend through
negation or conjunction. -/
inductive BExp.ReleaseSite : BExp → (AExp ⊕ BExp) → Type where
  | here {b} : ReleaseSite b (.inr b)
  | eqLeft {a b e} : AExp.ReleaseSite a e → ReleaseSite (.eq a b) (.inl e)
  | eqRight {a b e} : AExp.ReleaseSite b e → ReleaseSite (.eq a b) (.inl e)
  | leLeft {a b e} : AExp.ReleaseSite a e → ReleaseSite (.le a b) (.inl e)
  | leRight {a b e} : AExp.ReleaseSite b e → ReleaseSite (.le a b) (.inl e)
  | not {b e} : ReleaseSite b e → ReleaseSite (.not b) e
  | andLeft {a b e} : ReleaseSite a e → ReleaseSite (.and a b) e
  | andRight {a b e} : ReleaseSite b e → ReleaseSite (.and a b) e

/-- **Release sites in IMP commands.** `Cmd.ReleaseSite c e` locates an arithmetic or Boolean
expression `e` in command `c`. Sites may occur in an assignment's right-hand side, either
component of a sequence, a conditional's guard or either branch, or a loop's guard or body. -/
inductive Cmd.ReleaseSite : Cmd → (AExp ⊕ BExp) → Type where
  | assign {x a e} : AExp.ReleaseSite a e → ReleaseSite (.assign x a) (.inl e)
  | seqLeft {c d e} : ReleaseSite c e → ReleaseSite (.seq c d) e
  | seqRight {c d e} : ReleaseSite d e → ReleaseSite (.seq c d) e
  | iteGuard {b c d e} : BExp.ReleaseSite b e → ReleaseSite (.ite b c d) e
  | iteThen {b c d e} : ReleaseSite c e → ReleaseSite (.ite b c d) e
  | iteElse {b c d e} : ReleaseSite d e → ReleaseSite (.ite b c d) e
  | whileGuard {b c e} : BExp.ReleaseSite b e → ReleaseSite (.while b c) e
  | whileBody {b c e} : ReleaseSite c e → ReleaseSite (.while b c) e

/-- **IMP commands with declassification.** A command with declassification consists of its
ordinary IMP command and a list of marks. Each mark at an occurrence of `e` represents a
`declassify(e)` annotation, with no target level. An empty list marks no occurrences. -/
structure DeclassCmd where
  /-- **Erased command.** The ordinary IMP command underlying the annotated program. -/
  erase : Cmd
  /-- **Marks.** The arithmetic or Boolean expression and its occurrence for each annotation
  in the erased command. -/
  marks : List (Σ e, Cmd.ReleaseSite erase e)

namespace DeclassCmd

/-- **Escape-hatch expressions.** List the arithmetic and Boolean expressions at the marked
occurrences of an annotated command, retaining the given list order and multiplicities. -/
def escapeHatches (c : DeclassCmd) : List (AExp ⊕ BExp) :=
  c.marks.map Sigma.fst

/-- **Erasing supplied marks.** Erasing the annotations specified by `marks` on an IMP command
`c` gives `c`. -/
@[simp] theorem erase_mk (c : Cmd) (marks : List (Σ e, Cmd.ReleaseSite c e)) :
    (DeclassCmd.mk c marks).erase = c := rfl

/-- **Extracting supplied marks.** The escape hatches of `c` annotated at `marks` are the
expressions named at those sites, in the same order. -/
@[simp] theorem escapeHatches_mk (c : Cmd) (marks : List (Σ e, Cmd.ReleaseSite c e)) :
    (DeclassCmd.mk c marks).escapeHatches = marks.map Sigma.fst := by
  rfl

end DeclassCmd
end Cslib.IMP
