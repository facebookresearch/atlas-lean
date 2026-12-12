/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.Named.Untyped.DeBruijnAdequacy

/-!
# Tests for the adequacy of named, de Bruijn and locally nameless terms

Over `Var := ℕ`, with `x = 0` and `y = 1`:
* the context translation sends `λx. x y` to `abs (app (bvar 0) (fvar y))`, sends a name to the
  index of its first occurrence in the context (`λx. λx. x` to `abs (abs (bvar 0))`), and agrees
  with `toLocallyNameless` in the empty context;
* the de Bruijn form of `λx. ((λy. y x) x)` is `λ. ((λ. 0 1) 0)`, and that of the free name `y`
  in the context `[x, y]` is the index `1`.
-/

namespace Cslib.LambdaCalculus.Named.Untyped.DeBruijnAdequacyTests

open Cslib.LambdaCalculus.Named.Untyped.Adequacy
open Cslib.LambdaCalculus.Named.Untyped.LocallyNamelessBridge
open Cslib.Languages.LambdaCalculus.CEK (Tm)

/-- `λx. x y`. -/
def xy : Term ℕ := .abs 0 (.app (.var 0) (.var 1))

example : toLocallyNamelessIn [] xy = .abs (.app (.bvar 0) (.fvar 1)) := by decide

example : toLocallyNamelessIn [] xy = toLocallyNameless xy := toLocallyNamelessIn_nil xy

example : toLocallyNamelessIn [] (.abs 0 (.abs 0 (.var 0)) : Term ℕ) = .abs (.abs (.bvar 0)) := by
  decide

example : toLocallyNamelessIn [0, 0, 1] (.var 1 : Term ℕ) = .bvar 2 := by decide

/-- `λx. ((λy. y x) x)`. -/
def nested : Term ℕ := .abs 0 (.app (.abs 1 (.app (.var 1) (.var 0))) (.var 0))

example : toDeBruijn [] nested = .lam (.app (.lam (.app (.var 0) (.var 1))) (.var 0)) := by
  rfl

example : toDeBruijn [0, 1] (.var 1 : Term ℕ) = .var 1 := by rfl

end Cslib.LambdaCalculus.Named.Untyped.DeBruijnAdequacyTests
