/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace MetaMathlibExt

/-- The six abscissas in the factor-base table, in the printed order. -/
public def sieve4469Rows : Fin 6 → ℤ := ![62,63,67,71,72,83]

/-- Exponents of -1, 2, 5, 11, and 13 in each signed difference of squares. -/
public def sieve4469Exponents : Matrix (Fin 6) (Fin 5) ℕ :=
  !![1,0,4,0,0; 1,2,3,0,0; 0,2,1,0,0; 0,2,0,1,1; 0,0,1,1,1; 0,2,1,2,0]

/-- Binary parity check for a choice of rows. -/
public def sieve4469Parity (v : Fin 6 → ZMod 2) (j : Fin 5) : ZMod 2 :=
  ∑ i, v i * (sieve4469Exponents i j : ZMod 2)

/-- Multiply selected entries of a table. -/
public def sieve4469Product (v : Fin 6 → ZMod 2) (f : Fin 6 → ℤ) : ℤ :=
  ∏ i, if v i = 0 then 1 else f i

/-- **All square relations in the six-row table for 4469 and their exact gcd outcomes.**
For $x=62,63,67,71,72,83$ the numbers $x^2-4469=-625,-500,20,572,715,2420$ factor over
$-1,2,5,11,13$. Exactly eight sets of these rows have a square product; they are spanned by
$\{62,63,67\}$, $\{67,71,72\}$ and $\{67,83\}$. The four containing $83$ give the proper factors
$41$ and $109$ of $4469$, and the other four give only trivial gcds.

Source: Franz Lemmermeyer, *Algebraic Number Theory*, Bilkent, Fall 2006, §3.6, pp. 47–48,
<http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf#page=47>. The table and sample square
relations are printed; the full kernel and its partition are derived here. -/
public theorem sieve_4469_relation_kernel :
    (∀ i, sieve4469Rows i ^ 2 - 4469 =
      ∏ j, (![-1,2,5,11,13] j : ℤ) ^ sieve4469Exponents i j) ∧
    (∀ v : Fin 6 → ZMod 2, sieve4469Parity v = 0 ↔
      v = ![v 0,v 0,v 0 + v 3 + v 5,v 3,v 3,v 5]) ∧
    (∀ v : Fin 6 → ZMod 2, sieve4469Parity v = 0 →
      let A := sieve4469Product v sieve4469Rows
      let D := sieve4469Product v (fun i ↦ sieve4469Rows i ^ 2 - 4469)
      let B : ℤ := D.natAbs.sqrt
      B^2 = D ∧ A^2 ≡ B^2 [ZMOD 4469] ∧
        (Int.gcd (A-B) 4469, Int.gcd (A+B) 4469) =
          if v 5 = 0 then (4469,1) else (109,41)) := by
  decide +kernel

end MetaMathlibExt
