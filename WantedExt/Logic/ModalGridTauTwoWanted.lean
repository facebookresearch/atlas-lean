/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.Kripke

@[expose] public section

namespace WantedExt.Logic.ModalGridTauTwoWanted

inductive GridLabel where
  | P : Fin 3 → Fin 3 → GridLabel
  | A : Fin 3 → Fin 3 → GridLabel
  | B : Fin 3 → Fin 3 → GridLabel
  | E : Fin 3 → Fin 3 → Fin 3 → GridLabel
  | F : Fin 3 → Fin 3 → GridLabel
  | G : Fin 3 → Fin 3 → Fin 6 → GridLabel
  deriving DecidableEq, Repr

def succ3 (i : Fin 3) : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

def allFin3 : List (Fin 3) := [0, 1, 2]
def allFin6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]
def allFin6_3 : List (Fin 6) := [0, 1, 2]

def allLabels : List GridLabel :=
  allFin3.flatMap fun i =>
    allFin3.flatMap fun j =>
      [GridLabel.P i j, GridLabel.A i j, GridLabel.B i j, GridLabel.F i j] ++
      (allFin3.map fun k => GridLabel.E i j k) ++
      (allFin6.map fun l => GridLabel.G i j l)

def conjoin : List (Cslib.Modal.Formula GridLabel) → Cslib.Modal.Formula GridLabel
  | [] => Cslib.Modal.Formula.top
  | [p] => p
  | p :: ps => Cslib.Modal.Formula.and p (conjoin ps)

def disjoin : List (Cslib.Modal.Formula GridLabel) → Cslib.Modal.Formula GridLabel
  | [] => Cslib.Modal.Formula.bot
  | [p] => p
  | p :: ps => Cslib.Modal.Formula.or p (disjoin ps)

def followedBy (P : GridLabel) (Qs : List GridLabel) : Cslib.Modal.Formula GridLabel :=
  Cslib.Modal.Formula.imp (Cslib.Modal.Formula.atom P)
    (Cslib.Modal.Formula.and
      (conjoin (Qs.map (fun Q => Cslib.Modal.Formula.dia (Cslib.Modal.Formula.atom Q))))
      (Cslib.Modal.Formula.box
        (disjoin (Qs.map (fun Q => Cslib.Modal.Formula.atom Q)))))

def allLabelPairs : List (GridLabel × GridLabel) :=
  allLabels.flatMap fun Q =>
    allLabels.filterMap fun R =>
      if Q = R then none else some (Q, R)

def exactlyOne : Cslib.Modal.Formula GridLabel :=
  Cslib.Modal.Formula.and
    (disjoin (allLabels.map (fun Q => Cslib.Modal.Formula.atom Q)))
    (conjoin (allLabelPairs.map (fun p =>
      Cslib.Modal.Formula.neg
        (Cslib.Modal.Formula.and
          (Cslib.Modal.Formula.atom p.1)
          (Cslib.Modal.Formula.atom p.2)))))

def clauseP : Cslib.Modal.Formula GridLabel :=
  conjoin (allFin3.flatMap fun i =>
    allFin3.map fun j =>
      followedBy (GridLabel.P i j)
        [GridLabel.P (succ3 i) j, GridLabel.P i (succ3 j), GridLabel.A i j])

def clauseA : Cslib.Modal.Formula GridLabel :=
  conjoin (allFin3.flatMap fun i =>
    allFin3.map fun j =>
      followedBy (GridLabel.A i j)
        ([GridLabel.P (succ3 i) (succ3 j), GridLabel.F i j] ++
          (allFin3.map fun k => GridLabel.E i j k)))

def clauseE : Cslib.Modal.Formula GridLabel :=
  conjoin (allFin3.flatMap fun i =>
    allFin3.flatMap fun j =>
      allFin3.map fun k =>
        followedBy (GridLabel.E i j k) [GridLabel.A i j])

def clauseF : List (Cslib.Modal.Formula GridLabel) :=
  allFin3.flatMap fun i =>
    allFin3.map fun j =>
      followedBy (GridLabel.F i j) [GridLabel.B i j]

def clauseG : List (Cslib.Modal.Formula GridLabel) :=
  allFin3.flatMap fun i =>
    allFin3.flatMap fun j =>
      allFin6_3.map fun k =>
        followedBy (GridLabel.G i j k) [GridLabel.B i j]

def clauseFB : Cslib.Modal.Formula GridLabel := conjoin (clauseF ++ clauseG)

def clauseBOne (i j : Fin 3) : Cslib.Modal.Formula GridLabel :=
  Cslib.Modal.Formula.imp
    (Cslib.Modal.Formula.atom (GridLabel.B i j))
    (Cslib.Modal.Formula.and
      (Cslib.Modal.Formula.dia
        (Cslib.Modal.Formula.atom (GridLabel.P (succ3 i) (succ3 j))))
      (conjoin (allFin6.map (fun l =>
        Cslib.Modal.Formula.dia (Cslib.Modal.Formula.atom (GridLabel.G i j l))))))

def clauseB : Cslib.Modal.Formula GridLabel :=
  conjoin (allFin3.flatMap fun i =>
    allFin3.map fun j => clauseBOne i j)

def tauTwoFormula : Cslib.Modal.Formula GridLabel :=
  conjoin [exactlyOne, clauseP, clauseA, clauseE, clauseFB, clauseB]

/-- **The modal grid-label formula τ₂.** In the basic unimodal language over distinct atoms
`Pᵢⱼ`, `Aᵢⱼ`, `Bᵢⱼ`, `Eᵏᵢⱼ`, `Fᵢⱼ`, `Gˡᵢⱼ` with `i, j, k ∈ {0, 1, 2}` and `l ∈ {0, …, 5}`,
write `i⁺ = (i + 1) mod 3` and `j⁺ = (j + 1) mod 3`. For atoms `P, Q₁, …, Qᵣ`, `P` followed by
`Q₁, …, Qᵣ` is `P → (⋀ₐ ◇Qₐ ∧ □ ⋁ₐ Qₐ)` with `◇φ = ¬□¬φ`. Then `τ₂` is the formula `τ₁`,
the conjunction of: (1) the disjunction of all grid atoms and `¬(Q ∧ R)` for every ordered
pair `Q ≠ R`; (2) `Pᵢⱼ` followed by `Pᵢ₊ⱼ, Pᵢⱼ₊, Aᵢⱼ`; (3) `Aᵢⱼ` followed by
`Pᵢ₊ⱼ₊, Fᵢⱼ, E⁰ᵢⱼ, E¹ᵢⱼ, E²ᵢⱼ`; (4) `Eᵏᵢⱼ` followed by `Aᵢⱼ`; (5) `Fᵢⱼ` followed by `Bᵢⱼ`
and `Gᵏᵢⱼ` followed by `Bᵢⱼ` for `k ∈ {0, 1, 2}`; (6) `Bᵢⱼ → (◇Pᵢ₊ⱼ₊ ∧ ⋀ₗ ◇Gˡᵢⱼ)` over
`l = 0, …, 5`, with no box restriction. Boolean connectives and `◇` are the `Formula`
abbreviations. Source: J. Michaliszyn, J. Otop and P. Witkowski, *Satisfiability vs. Finite
Satisfiability in Elementary Modal Logics*, GandALF 2012, EPTCS 96 (2012), 141–154,
https://doi.org/10.4204/EPTCS.96.11, §3 (followed by), §4.3 (clauses (i)–(vi) of `τ₁`),
§5.2 (`τ₂ = τ₁`). -/
def_wanted modalGridTauTwo : { phi : Cslib.Modal.Formula GridLabel // phi = tauTwoFormula }

end WantedExt.Logic.ModalGridTauTwoWanted
