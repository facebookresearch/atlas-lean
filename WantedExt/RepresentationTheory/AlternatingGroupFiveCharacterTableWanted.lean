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
public import MathlibExt.GroupTheory.ClassFunction
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic

@[expose] public noncomputable section

namespace WantedExt.RepresentationTheory.AlternatingGroupFiveCharacterTableWanted

public theorem repId_mem : (1 : Equiv.Perm (Fin 5)) ∈ alternatingGroup (Fin 5) :=
  one_mem _

public theorem rep3Cycle_mem :
    Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 5) :=
  Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 1, by decide, rfl⟩
    ⟨1, 2, by decide, rfl⟩

public theorem repDoubleSwap_mem :
    Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3 ∈ alternatingGroup (Fin 5) :=
  Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 1, by decide, rfl⟩
    ⟨2, 3, by decide, rfl⟩

public theorem rep5CycleA_mem :
    (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2) * (Equiv.swap 2 3 * Equiv.swap 3 4) ∈
      alternatingGroup (Fin 5) :=
  mul_mem (Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 1, by decide, rfl⟩
    ⟨1, 2, by decide, rfl⟩) (Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨2, 3, by decide, rfl⟩ ⟨3, 4, by decide, rfl⟩)

public theorem rep5CycleB_mem :
    (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 2 1) * (Equiv.swap 1 3 * Equiv.swap 3 4) ∈
      alternatingGroup (Fin 5) :=
  mul_mem (Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 2, by decide, rfl⟩
    ⟨2, 1, by decide, rfl⟩) (Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨1, 3, by decide, rfl⟩ ⟨3, 4, by decide, rfl⟩)

public def repId : ↥(alternatingGroup (Fin 5)) := ⟨_, repId_mem⟩

public def rep3Cycle : ↥(alternatingGroup (Fin 5)) := ⟨_, rep3Cycle_mem⟩

public def repDoubleSwap : ↥(alternatingGroup (Fin 5)) := ⟨_, repDoubleSwap_mem⟩

public def rep5CycleA : ↥(alternatingGroup (Fin 5)) := ⟨_, rep5CycleA_mem⟩

public def rep5CycleB : ↥(alternatingGroup (Fin 5)) := ⟨_, rep5CycleB_mem⟩

public def rep : Fin 5 → ↥(alternatingGroup (Fin 5)) :=
  ![repId, rep3Cycle, repDoubleSwap, rep5CycleA, rep5CycleB]

public def rowTriv : Fin 5 → ℂ := ![1, 1, 1, 1, 1]

public def rowDeg3a : Fin 5 → ℂ :=
  ![3, 0, -1, ((1 + Real.sqrt 5) / 2 : ℂ), ((1 - Real.sqrt 5) / 2 : ℂ)]

public def rowDeg3b : Fin 5 → ℂ :=
  ![3, 0, -1, ((1 - Real.sqrt 5) / 2 : ℂ), ((1 + Real.sqrt 5) / 2 : ℂ)]

public def rowDeg4 : Fin 5 → ℂ := ![4, 1, 0, -1, -1]

public def rowDeg5 : Fin 5 → ℂ := ![5, -1, 1, 0, 0]

/-- **Character table of the alternating group $A_5$.** Let $A_5$ be the alternating group on
$\{1, 2, 3, 4, 5\}$, here `alternatingGroup (Fin 5)` with the points numbered $0$, $1$, $2$, $3$,
$4$ for the page's $1$, $2$, $3$, $4$, $5$. Then $A_5$ has exactly five isomorphism classes of
simple finite-dimensional complex representations; the identity, $(123)$, $(12)(34)$, $(12345)$
and $(13245)$ (as `rep 0`, `rep 1`, `rep 2`, `rep 3` and `rep 4`) represent the five conjugacy
classes of $A_5$, which have $1$, $20$, $15$, $12$ and $12$ elements; every irreducible character
of $A_5$ is a class function; and the characters of the five isomorphism classes are exactly the
five class functions whose values at these representatives are the rows `rowTriv` ($\chi_1$),
`rowDeg3a` ($\chi_2$), `rowDeg3b` ($\chi_3$), `rowDeg4` ($\chi_4$) and `rowDeg5` ($\chi_5$) of the
table on the page.

Sources: P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina,
*Introduction to representation theory*, arXiv:0901.0827v5, Example 3.15, pp. 41–42. -/
public theorem_wanted alternating_group_five_character_table :
    Nat.card (BurnsidePaqb.Irr ↥(alternatingGroup (Fin 5))) = 5
    ∧ Function.Bijective (fun i : Fin 5 => ConjClasses.mk (rep i))
    ∧ (BurnsidePaqb.conjClass (rep 0)).card = 1
    ∧ (BurnsidePaqb.conjClass (rep 1)).card = 20
    ∧ (BurnsidePaqb.conjClass (rep 2)).card = 15
    ∧ (BurnsidePaqb.conjClass (rep 3)).card = 12
    ∧ (BurnsidePaqb.conjClass (rep 4)).card = 12
    ∧ (∀ c : BurnsidePaqb.Irr ↥(alternatingGroup (Fin 5)),
        MathlibExt.GroupTheory.ClassFunctionWanted.IsClassFunction
          (BurnsidePaqb.Irr.charFun _ c))
    ∧ Set.image (fun c : BurnsidePaqb.Irr ↥(alternatingGroup (Fin 5)) =>
        fun i : Fin 5 => BurnsidePaqb.Irr.charFun _ c (rep i)) Set.univ
        = {rowTriv, rowDeg3a, rowDeg3b, rowDeg4, rowDeg5}

end WantedExt.RepresentationTheory.AlternatingGroupFiveCharacterTableWanted
