/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Ring.Parity

namespace MetaMathlibExt

@[expose] public section

/-- **Commutator subgroup of $\mathrm{GL}_2$ over a finite field of odd order.**
Let $F$ be a finite field with $|F|$ odd and $G = \mathrm{GL}_2(F)$. Then the commutator
subgroup $[G, G]$ equals $\mathrm{SL}_2(F)$, the subgroup of matrices of determinant one,
realized as the range of `Matrix.SpecialLinearGroup.toGL`.

Sources: P. Etingof et al., *Introduction to representation theory*,
<https://math.mit.edu/~etingof/reprbook.pdf>, §5.25.2, Proposition 5.25.1, pp. 137–138. -/
theorem_wanted commutator_gl2_eq_sl2_odd {F : Type*} [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) :
    commutator (GL (Fin 2) F) =
      (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) F →* GL (Fin 2) F).range

end

end MetaMathlibExt
