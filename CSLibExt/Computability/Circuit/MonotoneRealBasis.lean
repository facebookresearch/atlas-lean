/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Binary monotone real gates

A CSLib signature whose symbols are all monotone maps from pairs of reals to reals.
The interpretation applies each map to the values on its two incoming wires.
-/

@[expose] public section

namespace Cslib.Circuits

/-- **Binary monotone real signature.** The symbols are all monotone maps $\mathbb R^2 \to
\mathbb R$, for the coordinatewise order on the domain, and each takes exactly two arguments. -/
def monotoneRealSignature : Signature where
  Op := ℝ × ℝ →o ℝ
  Arity _ := 2

/-- **Binary monotone real interpretation.** A gate applies its monotone real map to the ordered
pair of its first and second argument values. -/
def monotoneRealInterpretation : Interpretation monotoneRealSignature ℝ :=
  fun (op : ℝ × ℝ →o ℝ) (x : Fin 2 → ℝ) => op (x 0, x 1)

/-- **Binary monotone real circuit line.** Given any map $f : \mathbb R^2 \to \mathbb R$ that is
nondecreasing in both arguments, and two wires among the inputs and preceding gates, place $f$
on those wires in that order. The two wires need not be distinct. -/
def Line.monotoneReal {n k : ℕ} (f : ℝ × ℝ →o ℝ) (a b : Wire n k) :
    Line monotoneRealSignature n k :=
  ⟨f, Fin.cases a (fun _ => b)⟩

/-- **Value of a binary monotone real line.** Given values for the input and preceding gate wires,
a line with map $f$ and argument wires $a,b$ evaluates to $f$ of the value on $a$ followed by
that on $b$. -/
@[simp] theorem Line.eval_monotoneReal {n k : ℕ} (f : ℝ × ℝ →o ℝ) (a b : Wire n k)
    (x : Fin n → ℝ) (y : Fin k → ℝ) :
    (Line.monotoneReal f a b).eval monotoneRealInterpretation x y =
      f (Wire.elim x y a, Wire.elim x y b) := rfl

end Cslib.Circuits
