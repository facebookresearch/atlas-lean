/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.Fueled

/-!
# Tests of the typed combinators for fueled machines

Each example builds a raw implementation of a small typed function from the combinators.
-/

open Cslib.Complexity.PolynomialEncoding.Fueled

-- Pairing and projections.
example : Rep (fun p : Bool × Bool => (p.2, p.1)) := Rep.pair Rep.snd Rep.fst

-- Composition and constants.
example : Rep (fun p : Bool × Bool => (true, p.1)) :=
  Rep.comp Rep.fst (Rep.pair (Rep.const true) Rep.id)

-- Lists: cons, tail, head with a default and emptiness.
example : Rep (fun p : Bool × List Bool => p.1 :: p.2) := Rep.cons

example : Rep (fun l : List Bool => l.tail) := Rep.tail

example : Rep (fun l : List Bool => l.headD false) := Rep.headD false

example : Rep (fun l : List Bool => l.isEmpty) := Rep.isEmpty

-- Appending a list and a single element.
example : Rep (fun p : List Bool × List Bool => p.1 ++ p.2) := Rep.append

example : Rep (fun p : Bool × List Bool => p.2 ++ [p.1]) := Rep.snoc

-- A conditional on the emptiness of a list.
example : Rep (fun l : List Bool => if l.isEmpty then [true] else l.tail) :=
  Rep.cond Rep.isEmpty (Rep.const [true]) Rep.tail

-- A function of bounded inputs is implemented by a finite-state scan.
example : Rep (fun p : Bool × Bool => p.1 && p.2) :=
  Rep.ofBounded _ 4 (by rintro ⟨a, b⟩; cases a <;> cases b <;> decide)

-- Case analysis on a list with a context.
example : Rep (fun p : List Bool × Bool => match p.1 with | [] => p.2 | a :: _ => a) := by
  convert Rep.listCase (α := Bool) (β := Bool) (γ := Bool) (g0 := fun b => b)
    (g1 := fun x => x.1) Rep.id Rep.fst using 1
  funext p
  rcases p with ⟨_ | ⟨a, t⟩, b⟩ <;> rfl
