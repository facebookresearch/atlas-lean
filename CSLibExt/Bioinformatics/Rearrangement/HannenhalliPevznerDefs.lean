/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.SortingByReversals
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Relation

/-!
# The definitions of the Hannenhalli–Pevzner duality theorem

The breakpoint graph of a signed permutation, its alternating cycles, the overlap graph of its gray
edges, and the hurdles and fortresses, as used by the statement `sdist_eq` of
`HannenhalliPevznerWanted`. They are moved here from that module, unchanged, so that the proof can
import them.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

open Cslib.Bioinformatics.Rearrangement.SortingByReversals

/-- The unsigned image `[0, u_1, …, u_{2n}, 2n + 1]` as natural numbers: the doubling `dbl π`
(`+x` becomes `2x - 1, 2x` and `-x` becomes `2x, 2x - 1`) framed by `0` and `2n + 1`. -/
def image (n : ℕ) (π : List ℤ) : List ℕ :=
  (0 :: dbl π ++ [((2 * n + 1 : ℕ) : ℤ)]).map Int.toNat

/-- The position of the value `v` in the unsigned image. -/
def pos (n : ℕ) (π : List ℤ) (v : ℕ) : ℕ :=
  (image n π).idxOf v

/-- One step along the alternating cycles: from position `x`, cross the black edge to the
position `x xor 1`, then the gray edge from its value `u` to the value `u xor 1`, and return the
position of that value. -/
def cycleStep (n : ℕ) (π : List ℤ) (x : ℕ) : ℕ :=
  pos n π ((image n π).getD (x ^^^ 1) 0 ^^^ 1)

open Classical in
/-- The positions in the orbit of `x` under `cycleStep`: one endpoint of each black edge of the
alternating cycle through `x`, traversed in one direction. -/
noncomputable def orbit (n : ℕ) (π : List ℤ) (x : ℕ) : Finset ℕ :=
  (Finset.range (2 * n + 2)).filter fun y => ∃ k, (cycleStep n π)^[k] x = y

open Classical in
/-- The number `c(π)` of alternating cycles that are not adjacencies. Each such cycle with `L ≥ 2`
black edges gives two orbits of `cycleStep` with `L` positions (one per direction), so `c(π)` is
half the number of orbits with at least two positions, each orbit counted at its least
position. -/
noncomputable def cycles (n : ℕ) (π : List ℤ) : ℕ :=
  ((Finset.range (2 * n + 2)).filter fun x =>
    (∀ y ∈ orbit n π x, x ≤ y) ∧ 2 ≤ (orbit n π x).card).card / 2

/-- The left end of the interval of gray edge `t`. -/
def left (n : ℕ) (π : List ℤ) (t : Fin (n + 1)) : ℕ :=
  min (pos n π (2 * t)) (pos n π (2 * t + 1))

/-- The right end of the interval of gray edge `t`. -/
def right (n : ℕ) (π : List ℤ) (t : Fin (n + 1)) : ℕ :=
  max (pos n π (2 * t)) (pos n π (2 * t + 1))

/-- Gray edge `t` is nontrivial: its endpoints are not the two ends `2s, 2s + 1` of a black
edge. -/
def IsNontrivial (n : ℕ) (π : List ℤ) (t : Fin (n + 1)) : Prop :=
  ¬ (right n π t = left n π t + 1 ∧ Even (left n π t))

/-- Gray edge `t` is oriented: its endpoints have positions of the same parity. -/
def IsOriented (n : ℕ) (π : List ℤ) (t : Fin (n + 1)) : Prop :=
  pos n π (2 * t) % 2 = pos n π (2 * t + 1) % 2

/-- Two nontrivial gray edges overlap: their intervals intersect and neither contains the
other. -/
def Overlap (n : ℕ) (π : List ℤ) (s t : Fin (n + 1)) : Prop :=
  IsNontrivial n π s ∧ IsNontrivial n π t ∧
    ((left n π s < left n π t ∧ left n π t < right n π s ∧ right n π s < right n π t) ∨
      (left n π t < left n π s ∧ left n π s < right n π t ∧ right n π t < right n π s))

open Classical in
/-- The component of gray edge `t`: the gray edges reachable from `t` in the overlap graph. -/
noncomputable def component (n : ℕ) (π : List ℤ) (t : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun s => Relation.ReflTransGen (Overlap n π) t s

open Classical in
/-- The unoriented components: components of nontrivial gray edges none of whose gray edges is
oriented. -/
noncomputable def unorientedComponents (n : ℕ) (π : List ℤ) : Finset (Finset (Fin (n + 1))) :=
  (Finset.univ.filter fun t => IsNontrivial n π t ∧
    ∀ s ∈ component n π t, ¬ IsOriented n π s).image (component n π)

/-- The positions of the endpoints of the gray edges of a component. -/
def points (n : ℕ) (π : List ℤ) (K : Finset (Fin (n + 1))) : Finset ℕ :=
  K.biUnion fun s => {left n π s, right n π s}

/-- On the circle of positions, `U` separates `V` from `W`: for some points `x` of `V` and `y`
of `W`, both arcs between `x` and `y` contain a point of `U`. -/
def Separates (n : ℕ) (π : List ℤ) (U V W : Finset (Fin (n + 1))) : Prop :=
  ∃ x ∈ points n π V, ∃ y ∈ points n π W,
    (∃ u ∈ points n π U, min x y < u ∧ u < max x y) ∧
      ∃ u ∈ points n π U, u < min x y ∨ max x y < u

/-- `U` is a hurdle among the unoriented components `𝒰`: `U ∈ 𝒰` and `U` separates no two other
components of `𝒰`. -/
def IsHurdle (n : ℕ) (π : List ℤ) (𝒰 : Finset (Finset (Fin (n + 1))))
    (U : Finset (Fin (n + 1))) : Prop :=
  U ∈ 𝒰 ∧ ¬ ∃ V ∈ 𝒰, ∃ W ∈ 𝒰, V ≠ U ∧ W ≠ U ∧ Separates n π U V W

open Classical in
/-- The number `h(π)` of hurdles. -/
noncomputable def hurdles (n : ℕ) (π : List ℤ) : ℕ :=
  ((unorientedComponents n π).filter (IsHurdle n π (unorientedComponents n π))).card

/-- `U` is a superhurdle: a hurdle such that, after removing `U`, some unoriented component that
was not a hurdle becomes a hurdle. -/
def IsSuperhurdle (n : ℕ) (π : List ℤ) (U : Finset (Fin (n + 1))) : Prop :=
  IsHurdle n π (unorientedComponents n π) U ∧
    ∃ V ∈ unorientedComponents n π, ¬ IsHurdle n π (unorientedComponents n π) V ∧
      IsHurdle n π ((unorientedComponents n π).erase U) V

/-- `π` is a fortress: it has an odd number of hurdles, and every hurdle is a superhurdle. -/
def IsFortress (n : ℕ) (π : List ℤ) : Prop :=
  Odd (hurdles n π) ∧
    ∀ U, IsHurdle n π (unorientedComponents n π) U → IsSuperhurdle n π U

end WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted
