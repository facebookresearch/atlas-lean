/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MiddleQualifierPairingWindow
import Mathlib.Tactic

-- Enumerate the eight possible pair outcomes on ticket probabilities. This
-- checks exact qualification rather than a reduced matching score.
private def one (x y z : ℕ) := x*(10000-y)*(10000-z)+(10000-x)*y*(10000-z)+(10000-x)*(10000-y)*z
private def panels (a b c d e f : ℕ) :=
  let row := fun x p q r s =>
    [one x (p*q) (r*s),one x (p*r) (q*s),one x (p*s) (q*r)]
  row (a*b) c d e f++row (a*c) b d e f++row (a*d) b c e f++row (a*e) b c d f++row (a*f) b c d e
private def middleWins (a b c d e f : ℕ) :=
  let v := one (a*f) (b*c) (d*e)
  let scores := panels a b c d e f
  scores.all (· ≤ v) && scores.count v==1

example : middleWins 16 71 72 73 75 92=true ∧ middleWins 65 71 72 86 93 96=false := by decide
