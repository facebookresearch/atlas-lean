/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum

/-!
# Triangle-free quarnets and the Squirrel scores

A four-cycle stores the unordered adjacency pairs of its labelled circular order,
so changing the starting point or direction does not change the quarnet.

Source: Holtgrefe et al., *Squirrel*, <https://doi.org/10.1093/molbev/msaf067>,
“Phylogenetic Networks and Quarnets” and equations (3)–(6).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.QuarnetPuzzling

/-- The pairs of consecutive elements of a circular list, including the closing pair.

Derived here: an unordered pair represents either direction of an adjacency.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Fig. 9d and Eq. (6). -/
def cyclicPairs {X : Type*} [DecidableEq X] : List X → Finset (Finset X)
  | [] => ∅
  | a :: t => (((a :: t).zip (t ++ [a])).map (fun p => {p.1, p.2})).toFinset

/-- A triangle-free quarnet shape: the two sides of a quartet split, or the adjacency
pairs of a four-cycle together with its leaf below the reticulation.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, “Quarnets,” Fig. 9d. -/
inductive Shape (X : Type*) where
  | quartet (sides : Finset (Finset X))
  | cycle (pairs : Finset (Finset X)) (below : X)

/-- A shape is on the four leaves `L` if it is a two-by-two quartet partition, or
comes from a cyclic ordering of those four distinct leaves with its marked leaf in `L`.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, “Quarnets,” Fig. 9d. -/
def Shape.ValidOn {X : Type*} [DecidableEq X] (L : Finset X) : Shape X → Prop
  | .quartet sides => ∃ A B : Finset X,
      A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧ A ∪ B = L ∧ sides = {A, B}
  | .cycle pairs r => ∃ order : List X,
      order.Nodup ∧ order.length = 4 ∧ order.toFinset = L ∧ pairs = cyclicPairs order ∧ r ∈ L

/-- A label-preserving dense quarnet input gives exactly one shape on each four-set.

Derived here: the types of the indices encode the dense-input requirement.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, “Squirrel: Main Algorithm.” -/
abbrev FourSet (X : Type*) := {L : Finset X // L.card = 4}

/-- A dense input of triangle-free quarnets, with one valid shape per four-set.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, “Squirrel: Main Algorithm.” -/
structure DenseInput (X : Type*) [DecidableEq X] where
  shape : FourSet X → Shape X
  valid : ∀ L, (shape L).ValidOn L.val

/-- The weighted input assigns each quarnet a confidence in `[0,1]`.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, “Squirrel: Main Algorithm.” -/
structure WeightedInput (X : Type*) [DecidableEq X] extends DenseInput X where
  weight : FourSet X → ℝ
  weight_mem : ∀ L, weight L ∈ Set.Icc 0 1

/-- The unit weighting used for combinatorial consistency.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, “Squirrel: Main Algorithm.” -/
def DenseInput.unitWeights {X : Type*} [DecidableEq X] (Q : DenseInput X) : WeightedInput X :=
  ⟨Q, fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩⟩

/-- The quartet sides of a shape, or no split for a four-cycle.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, “Quarnets.” -/
def Shape.quartetSides {X : Type*} : Shape X → Option (Finset (Finset X))
  | .quartet s => some s
  | .cycle _ _ => none

/-- The skeleton omits the reticulation mark and retains the quartet split or cycle adjacency.

Derived here: the tag distinguishes quartet and cycle skeletons during voting.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B1, Fig. 11. -/
def Shape.skeleton {X : Type*} : Shape X → Bool × Finset (Finset X)
  | .quartet s => (false, s)
  | .cycle p _ => (true, p)

/-- The marked leaf of a cycle, or no mark for a quartet tree.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, “Quarnets,” Fig. 9d. -/
def Shape.mark {X : Type*} : Shape X → Option X
  | .quartet _ => none
  | .cycle _ r => some r

/-- The quartet split obtained by intersecting the two sides of a split with four labels.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A3, Eq. (4). -/
def restrictedSides {X : Type*} [DecidableEq X] [Fintype X] (A L : Finset X) : Finset (Finset X) :=
  {A ∩ L, Aᶜ ∩ L}

/-- The four-set has two labels on each side of a split.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A3, Eq. (4). -/
def TwoTwo {X : Type*} [DecidableEq X] [Fintype X] (A L : Finset X) : Prop :=
  (A ∩ L).card = 2 ∧ (Aᶜ ∩ L).card = 2

/-- Eq. (4): weight supporting `A|Aᶜ` divided by total weight on the two-by-two four-sets.
A zero total weight returns zero by real division, not a measured support fraction.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A3, Eq. (4). -/
noncomputable def splitSupport {X : Type*} [DecidableEq X] [Fintype X]
    (Q : WeightedInput X) (A : Finset X) : ℝ := by
  classical
  let _ := Fintype.ofFinite (FourSet X)
  let Ls := Finset.univ.filter (fun L : FourSet X => TwoTwo A L.val)
  exact (∑ L ∈ Ls.filter (fun L => (Q.shape L).quartetSides = some (restrictedSides A L.val)),
      Q.weight L) / ∑ L ∈ Ls, Q.weight L

/-- Eq. (3): the weight of quarnets on which the input and candidate agree, divided
by total input weight. A zero total weight returns zero by real division.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Eq. (3). -/
noncomputable def agreementScore {X : Type*} [DecidableEq X] [Fintype X]
    (Q : WeightedInput X) (R : DenseInput X) : ℝ := by
  classical
  let _ := Fintype.ofFinite (FourSet X)
  exact (∑ L : FourSet X, if Q.shape L = R.shape L then Q.weight L else 0) / ∑ L, Q.weight L

/-- For Eq. (6), two leaves are close if on the same side of a quartet split
or adjacent in a cycle. The reticulation mark does not affect closeness.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B2, Eq. (6). -/
def Shape.Close {X : Type*} [DecidableEq X] (a b : X) : Shape X → Prop
  | .quartet s => {a, b} ∈ s
  | .cycle p _ => {a, b} ∈ p

/-- The weighted contribution from one quarnet to the tour distance.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B2, Eq. (6). -/
noncomputable def pairCost {X : Type*} [DecidableEq X] (q : Shape X) (w : ℝ) (a b : X) : ℝ := by
  classical
  exact if q.Close a b then (3 - w) / 2 else (3 + w) / 2

/-- A unit-weight quarnet contributes one for a close pair and two otherwise.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B2 after Eq. (6). -/
theorem pairCost_unit {X : Type*} [DecidableEq X] (q : Shape X) (a b : X) :
    (q.Close a b → pairCost q 1 a b = 1) ∧ (¬ q.Close a b → pairCost q 1 a b = 2) := by
  constructor <;> intro h <;> norm_num [pairCost, h]

/-- The representative distance sums pair costs over the quarnets containing the pair.
The diagonal is zero.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B2, Eq. (5). -/
noncomputable def representativeDistance {X : Type*} [DecidableEq X] [Fintype X]
    (Q : WeightedInput X) (a b : X) : ℝ := by
  classical
  let _ := Fintype.ofFinite (FourSet X)
  exact if a = b then 0 else
    ∑ L : FourSet X, if a ∈ L.val ∧ b ∈ L.val then pairCost (Q.shape L) (Q.weight L) a b else 0

end Domains.Biology.Phylogenetics.QuarnetPuzzling
