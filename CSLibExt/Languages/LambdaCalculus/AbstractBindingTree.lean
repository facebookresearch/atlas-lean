/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Init

/-!
# Abstract binding trees and alpha-equivalence

A single-sorted signature gives each operator an ordered list of argument positions and specifies
how many variables each argument binds. Trees use names for free variables and finite indices
for bound variables. In each argument, the new binder positions precede the surrounding ones.

## References

* Robert Harper, *Practical Foundations for Programming Languages*, 2nd ed., Cambridge University
  Press, 2016, §1.2 “Abstract Binding Trees” (abstractors, generalized arities and identification
  up to α-equivalence). We specialize to a single sort and encode binding positions directly.
-/

public section

universe u v

namespace Cslib.Languages

/-- **Abstract binding trees up to α-equivalence.** Fix a type of operators `Op`, a type of free
names `Name`, an arity `arity o` for each operator `o`, and a binder count `binds o i` for each
argument position `i` of `o`. With `n` surrounding binder slots, a tree is a free name, a
reference to one of the `n` slots, or an operator application. Argument `i` is an abstractor:
its body has `binds o i + n` slots, the new slots in binder order followed by the surrounding
slots. A zero binder count adds no slots, and a nullary operator needs no bodies.

At `n = 0` there are no surrounding binders, but free names are still allowed. Bound names
are absent: equality of trees preserves free names, operator labels, argument positions and
binding references, not the names chosen for the slots. With an infinite name type and
decidable equality, resolution of named syntax realizes exactly these α-classes at depth zero.
The tree type itself does not require an infinite name supply. This is the single-sorted form of
Harper, *Practical Foundations for Programming Languages*, 2nd ed., §1.2. -/
inductive AbstractBindingTree {Op : Type u} (arity : Op → Nat)
    (binds : (o : Op) → Fin (arity o) → Nat) (Name : Type v) : Nat → Type (max u v) where
  /-- A free occurrence of the name `x` at any binder depth. -/
  | fvar {n : Nat} (x : Name) : AbstractBindingTree arity binds Name n
  /-- An occurrence referring to the in-scope binder slot `i`. -/
  | bvar {n : Nat} (i : Fin n) : AbstractBindingTree arity binds Name n
  /-- An application of `o` whose `i`th argument has `binds o i` additional local binder slots. -/
  | op {n : Nat} (o : Op) (args : (i : Fin (arity o)) → AbstractBindingTree arity binds Name
      (binds o i + n)) : AbstractBindingTree arity binds Name n

end Cslib.Languages
