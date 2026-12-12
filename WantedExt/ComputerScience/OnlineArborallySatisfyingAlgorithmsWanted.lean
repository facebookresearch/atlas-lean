/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.ArborallySatisfied
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin

@[expose] public section

set_option autoImplicit false

namespace WantedExt.ComputerScience.OnlineArborallySatisfyingAlgorithmsWanted

noncomputable def pointSetReal {n : ℕ} (requests : List (Fin n)) : Finset (ℝ × ℝ) :=
  Finset.univ.image fun i : Fin requests.length =>
    (((requests[i].val : ℝ) + 1, (i.val : ℝ) + 1))

noncomputable def addedUpTo {n : ℕ} (next : List (Fin n) → Finset (ℝ × ℝ))
    (requests : List (Fin n)) (t : ℕ) : Finset (ℝ × ℝ) :=
  Finset.biUnion (Finset.range t) (fun s => next (requests.take (s + 1)))

noncomputable def outputUpTo {n : ℕ} (next : List (Fin n) → Finset (ℝ × ℝ))
    (requests : List (Fin n)) (t : ℕ) : Finset (ℝ × ℝ) :=
  pointSetReal (requests.take t) ∪ addedUpTo next requests t

structure OnlineArborallySatisfyingSpecification where
  isAlgorithm : (∀ (n : ℕ), List (Fin n) → Finset (ℝ × ℝ)) → Prop
  cost : (∀ (n : ℕ), List (Fin n) → Finset (ℝ × ℝ)) → ∀ (n : ℕ), List (Fin n) → ℕ

/-- **Online arborally satisfying algorithms.** The specification of online arborally
satisfying algorithms over `n`-key access sequences, bundling the predicate `isAlgorithm`
on step functions with the cost function `cost`. A step function `f` maps, for every number
of keys `n`, each observed access prefix to the finite set of points it adds in the current
row. `isAlgorithm f` holds exactly when every added point lies in the row just seen and on
the key grid, `p ∈ f n pref → p.2 = (pref.length : ℝ) ∧ ∃ key : Fin n,
p.1 = (key.val : ℝ) + 1`, and every prefix of every access sequence closes to an arborally
satisfied set: for all `requests` and all `t` with `1 ≤ t ≤ requests.length`,
`outputUpTo (f n) requests t` is arborally satisfied, where `outputUpTo` is the union of
`P(X)` restricted to times `≤ t`, that is `pointSetReal (requests.take t)`, with the rows
added so far, the union over `s < t` of `f n (requests.take (s + 1))`. Points use one-based
keys and times, so `pointSetReal requests = {(requests[i] + 1, i + 1)}` over
`i : Fin requests.length`. The cost of `f` on `requests` is the total number of points in
the output, `cost f n requests = (outputUpTo (f n) requests requests.length).card`. Source:
Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane and Mihai Pătraşcu, "The Geometry of
Binary Search Trees", SODA (2009). -/
def_wanted onlineArborallySatisfyingAlgorithm :
  { spec : OnlineArborallySatisfyingSpecification //
    (∀ f : ∀ (n : ℕ), List (Fin n) → Finset (ℝ × ℝ), spec.isAlgorithm f ↔
      (∀ (n : ℕ) (pref : List (Fin n)) (p : ℝ × ℝ), p ∈ f n pref →
        p.2 = (pref.length : ℝ) ∧ ∃ key : Fin n, p.1 = (key.val : ℝ) + 1) ∧
      (∀ (n : ℕ) (requests : List (Fin n)) (t : ℕ), 1 ≤ t → t ≤ requests.length →
        Cslib.Algorithms.Lean.BinarySearchTree.AccessModel.IsArborallySatisfied
          (outputUpTo (f n) requests t))) ∧
    (∀ (f : ∀ (n : ℕ), List (Fin n) → Finset (ℝ × ℝ)) (n : ℕ) (requests : List (Fin n)),
      spec.cost f n requests = (outputUpTo (f n) requests requests.length).card) }

end WantedExt.ComputerScience.OnlineArborallySatisfyingAlgorithmsWanted
