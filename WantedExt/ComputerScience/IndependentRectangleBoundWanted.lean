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
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Nodup
public import Mathlib.Order.Interval.Set.UnorderedInterval

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

noncomputable def pointSetReal {n : ℕ} (requests : List (Fin n)) : Finset (ℝ × ℝ) :=
  Finset.univ.image fun i : Fin requests.length =>
    (((requests[i].val : ℝ) + 1, (i.val : ℝ) + 1))

def IsUnsatisfiedRect {n : ℕ} (requests : List (Fin n))
    (R : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  R.1 ∈ pointSetReal requests ∧ R.2 ∈ pointSetReal requests ∧ R.1.2 < R.2.2 ∧
    ¬∃ r ∈ pointSetReal requests, r ≠ R.1 ∧ r ≠ R.2 ∧
      r.1 ∈ Set.uIcc R.1.1 R.2.1 ∧ r.2 ∈ Set.uIcc R.1.2 R.2.2

def IsRectCorner (R : (ℝ × ℝ) × (ℝ × ℝ)) (c : ℝ × ℝ) : Prop :=
  c = R.1 ∨ c = (R.1.1, R.2.2) ∨ c = (R.2.1, R.1.2) ∨ c = R.2

def IsStrictlyInsideRect (S : (ℝ × ℝ) × (ℝ × ℝ)) (c : ℝ × ℝ) : Prop :=
  c.1 ∈ Set.uIoo S.1.1 S.2.1 ∧ c.2 ∈ Set.uIoo S.1.2 S.2.2

def AreIndependentRects {n : ℕ} (requests : List (Fin n))
    (R S : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  IsUnsatisfiedRect requests R ∧ IsUnsatisfiedRect requests S ∧
    (∀ c, IsRectCorner R c → ¬IsStrictlyInsideRect S c) ∧
    (∀ c, IsRectCorner S c → ¬IsStrictlyInsideRect R c)

def IsPairwiseIndependentFamily {n : ℕ} (requests : List (Fin n))
    (F : Finset ((ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  (∀ R ∈ F, IsUnsatisfiedRect requests R) ∧
    (∀ R ∈ F, ∀ S ∈ F, R ≠ S → AreIndependentRects requests R S)

/-- **Independent rectangle bound.** For a permutation access sequence `X` on `n` keys,
with `requests.Nodup` and point set `P(X) = {(xₜ + 1, t + 1) | t < m}` in `ℝ²`,
`IRB(X)` is the maximum cardinality `k = max {|F|}` over pairwise independent families
`F` of rectangles spanned by points of `P(X)`. A rectangle `R = (p, q)` with
`p, q ∈ P(X)` and `p.2 < q.2` is unsatisfied when no other `r ∈ P(X)` lies in the
closed rectangle `r.1 ∈ uIcc p.1 q.1 ∧ r.2 ∈ uIcc p.2 q.2`. Two rectangles are
independent when both are unsatisfied and no corner of either lies strictly inside
(`uIoo`) the other. A family requires each member unsatisfied (covering size `< 2`)
and each distinct pair independent. Times are distinct by construction; `Nodup`
gives distinct keys, so distinct points differ in both coordinates.

Source: Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane and Mihai Pătraşcu,
"The Geometry of Binary Search Trees", SODA (2009).
-/
def_wanted independentRectangleBound {n : ℕ} (requests : List (Fin n))
    (hperm : requests.Nodup) :
    {k : ℕ // (∃ F : Finset ((ℝ × ℝ) × (ℝ × ℝ)),
      IsPairwiseIndependentFamily requests F ∧ F.card = k) ∧
      (∀ F : Finset ((ℝ × ℝ) × (ℝ × ℝ)),
        IsPairwiseIndependentFamily requests F → F.card ≤ k)}

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
