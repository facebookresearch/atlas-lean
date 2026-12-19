/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.End
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import MathlibExt.GroupTheory.TransvectionCommutatorUnipotentKourovka10Problem46

@[expose] public section

namespace WantedExt.GroupTheory.ElementaryTransvectionConjugacyWanted

open MathlibExt.GroupTheory.TransvectionCommutatorUnipotentKourovka10Problem46Wanted
  (IsElementaryTransvection)

/-- **Conjugacy of elementary transvections in the special linear group.** Let $F$ be a field
and $n \ge 3$. Every elementary transvection $\tau \in \mathrm{GL}_n(F)$, meaning
$\tau = I_n + \lambda E_{ij}$ for distinct $i,j$ and $\lambda \in F^\times$, admits
$g \in \mathrm{SL}_n(F)$ such that $g\tau g^{-1} = I_n + E_{12}$, where $I_n$ is the identity
matrix and $E_{ij}$ is the matrix with a single $1$ in row $i$, column $j$, and zeros elsewhere.

Source: Keith Conrad, *Simplicity of $\mathrm{PSL}_n(F)$*, §4, Theorem 4.3, p. 7,
<https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf>. -/
theorem_wanted elementaryTransvection_conjugate
    (F : Type*) [Field F] (n : ℕ) (hn : 3 ≤ n)
    (τ : GL (Fin n) F) (hτ : IsElementaryTransvection τ) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) F,
      (MulAut.conj (Matrix.SpecialLinearGroup.toGL g) τ : Matrix (Fin n) (Fin n) F) =
        1 + Matrix.single (Fin.castLE hn (0 : Fin 3)) (Fin.castLE hn (1 : Fin 3)) 1

end WantedExt.GroupTheory.ElementaryTransvectionConjugacyWanted
