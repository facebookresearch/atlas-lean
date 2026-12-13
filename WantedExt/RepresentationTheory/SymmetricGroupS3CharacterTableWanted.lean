/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.BurnsidePaqbReduction
public import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace WantedExt.RepresentationTheory.SymmetricGroupS3CharacterTableWanted

open BurnsidePaqb Equiv

def transposition12 : Perm (Fin 3) := swap 0 1

def cycle123 : Perm (Fin 3) := swap 0 1 * swap 1 2

/-- **Character table of the symmetric group $S_3$.** The symmetric group $S_3$,
realized as the permutations of `Fin 3`, has exactly three isomorphism classes of
simple finite-dimensional complex representations. The identity, the transposition
$(12)$ and the $3$-cycle $(123)$ represent the three conjugacy classes of $S_3$,
which have $1$, $3$ and $2$ elements respectively. The characters of the three
isomorphism classes are exactly the three class functions on $S_3$ whose values at
these representatives are the rows of the table below, which determine each character
since characters are class functions:
$$ \begin{array}{c|ccc} & 1 & (12) & (123) \\ \hline
\chi_1 & 1 & 1 & 1 \\ \chi_2 & 1 & -1 & 1 \\ \chi_3 & 2 & 0 & -1 \end{array} $$

Sources: P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and
E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, §3.8, p. 40;
§3.3, p. 35, https://arxiv.org/abs/0901.0827v5. -/
public theorem_wanted symmetric_group_s3_character_table :
    ∃ c1 c2 c3 : Irr (Perm (Fin 3)),
      c1 ≠ c2 ∧
      c1 ≠ c3 ∧
      c2 ≠ c3 ∧
      (∀ c, c = c1 ∨ c = c2 ∨ c = c3) ∧
      (∀ g : Perm (Fin 3), IsConj g 1 ∨ IsConj g transposition12 ∨ IsConj g cycle123) ∧
      ¬ IsConj transposition12 1 ∧
      ¬ IsConj cycle123 1 ∧
      ¬ IsConj cycle123 transposition12 ∧
      (conjClass (1 : Perm (Fin 3))).card = 1 ∧
      (conjClass transposition12).card = 3 ∧
      (conjClass cycle123).card = 2 ∧
      Irr.charFun _ c1 1 = 1 ∧
      Irr.charFun _ c1 transposition12 = 1 ∧
      Irr.charFun _ c1 cycle123 = 1 ∧
      Irr.charFun _ c2 1 = 1 ∧
      Irr.charFun _ c2 transposition12 = -1 ∧
      Irr.charFun _ c2 cycle123 = 1 ∧
      Irr.charFun _ c3 1 = 2 ∧
      Irr.charFun _ c3 transposition12 = 0 ∧
      Irr.charFun _ c3 cycle123 = -1

end WantedExt.RepresentationTheory.SymmetricGroupS3CharacterTableWanted
