/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality
public import MathlibExt.GroupTheory.BurnsidePaqbReduction
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public noncomputable section

namespace WantedExt.RepresentationTheory.AlternatingGroup4CharacterTableWanted

def p123 : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 1 2

def p132 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 1 3

def p12_34 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 3 0

theorem p123_mem : p123 ∈ alternatingGroup (Fin 4) :=
  Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    (Equiv.Perm.swap_isSwap_iff.mpr (by decide))
    (Equiv.Perm.swap_isSwap_iff.mpr (by decide))

theorem p132_mem : p132 ∈ alternatingGroup (Fin 4) :=
  Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    (Equiv.Perm.swap_isSwap_iff.mpr (by decide))
    (Equiv.Perm.swap_isSwap_iff.mpr (by decide))

theorem p12_34_mem : p12_34 ∈ alternatingGroup (Fin 4) :=
  Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    (Equiv.Perm.swap_isSwap_iff.mpr (by decide))
    (Equiv.Perm.swap_isSwap_iff.mpr (by decide))

def r123 : ↥(alternatingGroup (Fin 4)) := ⟨p123, p123_mem⟩

def r132 : ↥(alternatingGroup (Fin 4)) := ⟨p132, p132_mem⟩

def r12_34 : ↥(alternatingGroup (Fin 4)) := ⟨p12_34, p12_34_mem⟩

def eps : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- **Character table of the alternating group $A_4$.** Let $A_4$ be the alternating group on
$\{1, 2, 3, 4\}$, realized as `↥(alternatingGroup (Fin 4))` with `(0 : Fin 4)` read as $4$,
and let $\varepsilon = e^{2\pi i/3}$. Then $A_4$ has exactly four isomorphism classes of
simple finite-dimensional complex representations. The identity, $(123)$, $(132)$ and
$(12)(34)$ represent the four conjugacy classes of $A_4$, which have $1$, $4$, $4$ and $3$
elements, and the characters of the four isomorphism classes are exactly the four class
functions whose values at these representatives are the rows of the following table:

|               | $\mathrm{id}$ | $(123)$ | $(132)$ | $(12)(34)$ |
| ------------- | ------------- | -------- | -------- | ---------- |
| class size    | $1$           | $4$      | $4$      | $3$        |
| $\chi_1$      | $1$           | $1$      | $1$      | $1$        |
| $\chi_2$      | $1$           | $\varepsilon$ | $\varepsilon^2$ | $1$ |
| $\chi_3$      | $1$           | $\varepsilon^2$ | $\varepsilon$ | $1$ |
| $\chi_4$      | $3$           | $0$      | $0$      | $-1$       |

Sources: P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and
E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, §3.8, pp. 40–41. -/
public theorem_wanted alternatingGroup4_character_table :
    (BurnsidePaqb.conjClass (1 : ↥(alternatingGroup (Fin 4)))).card = 1 ∧
    (BurnsidePaqb.conjClass r123).card = 4 ∧
    (BurnsidePaqb.conjClass r132).card = 4 ∧
    (BurnsidePaqb.conjClass r12_34).card = 3 ∧
    (∀ g : ↥(alternatingGroup (Fin 4)),
      g ∈ BurnsidePaqb.conjClass (1 : ↥(alternatingGroup (Fin 4))) ∨
      g ∈ BurnsidePaqb.conjClass r123 ∨
      g ∈ BurnsidePaqb.conjClass r132 ∨
      g ∈ BurnsidePaqb.conjClass r12_34) ∧
    ¬ IsConj (1 : ↥(alternatingGroup (Fin 4))) r123 ∧
    ¬ IsConj (1 : ↥(alternatingGroup (Fin 4))) r132 ∧
    ¬ IsConj (1 : ↥(alternatingGroup (Fin 4))) r12_34 ∧
    ¬ IsConj r123 r132 ∧
    ¬ IsConj r123 r12_34 ∧
    ¬ IsConj r132 r12_34 ∧
    ∃ c1 c2 c3 c4 : BurnsidePaqb.Irr ↥(alternatingGroup (Fin 4)),
      c1 ≠ c2 ∧
      c1 ≠ c3 ∧
      c1 ≠ c4 ∧
      c2 ≠ c3 ∧
      c2 ≠ c4 ∧
      c3 ≠ c4 ∧
      (∀ c : BurnsidePaqb.Irr ↥(alternatingGroup (Fin 4)),
        c = c1 ∨ c = c2 ∨ c = c3 ∨ c = c4) ∧
      BurnsidePaqb.Irr.charFun _ c1 1 = 1 ∧
      BurnsidePaqb.Irr.charFun _ c1 r123 = 1 ∧
      BurnsidePaqb.Irr.charFun _ c1 r132 = 1 ∧
      BurnsidePaqb.Irr.charFun _ c1 r12_34 = 1 ∧
      BurnsidePaqb.Irr.charFun _ c2 1 = 1 ∧
      BurnsidePaqb.Irr.charFun _ c2 r123 = eps ∧
      BurnsidePaqb.Irr.charFun _ c2 r132 = eps ^ 2 ∧
      BurnsidePaqb.Irr.charFun _ c2 r12_34 = 1 ∧
      BurnsidePaqb.Irr.charFun _ c3 1 = 1 ∧
      BurnsidePaqb.Irr.charFun _ c3 r123 = eps ^ 2 ∧
      BurnsidePaqb.Irr.charFun _ c3 r132 = eps ∧
      BurnsidePaqb.Irr.charFun _ c3 r12_34 = 1 ∧
      BurnsidePaqb.Irr.charFun _ c4 1 = 3 ∧
      BurnsidePaqb.Irr.charFun _ c4 r123 = 0 ∧
      BurnsidePaqb.Irr.charFun _ c4 r132 = 0 ∧
      BurnsidePaqb.Irr.charFun _ c4 r12_34 = -1

end WantedExt.RepresentationTheory.AlternatingGroup4CharacterTableWanted
