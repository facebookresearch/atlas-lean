/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.Certificate
public import Cslib.Computability.QueryComplexity.Measures
public import MathlibExt.Algebra.MvPolynomial.Multilinearize
public import Mathlib.Data.Nat.Find
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Decision-tree depth and Boolean polynomial degree

We extend the query measures of `Cslib.Computability.QueryComplexity.Measures` with minimum
worst-case decision-tree depth and value-specific certificate complexity. The trees and
path certificates are those of `StatMech.OSSS`. We use the `0`/`1` convention of
`MvPolynomial.bit` to show that agreement on the cube determines a multilinear polynomial.

See Buhrman and de Wolf, [Complexity measures and decision tree complexity:
a survey](https://homepages.cwi.nl/~rdewolf/publ/qc/dectree.pdf), §§2.2, 3.1, 4.1–4.2.
-/

@[expose] public section

namespace Cslib.QueryComplexity

open StatMech.OSSS

variable {E : Type*}

/-- A tree computes `f` if its evaluation agrees with `f` on every input. -/
def Computes (t : DecisionTree E) (f : (E → Bool) → Bool) : Prop := ∀ x, t.eval x = f x

section QueryList

variable [DecidableEq E]

/-- Query the given list of coordinates and evaluate `f` at the resulting assignment,
with all other coordinates initialized to `false`. The earlier query takes precedence
if a coordinate occurs more than once. -/
def queryList (f : (E → Bool) → Bool) : List E → DecisionTree E
  | [] => .leaf (f fun _ => false)
  | i :: is => .node i (queryList (fun x => f (Function.update x i true)) is)
      (queryList (fun x => f (Function.update x i false)) is)

/-- A list-query tree has depth equal to the length of the list. -/
theorem queryList_depth (f : (E → Bool) → Bool) (is : List E) :
    (queryList f is).depth = is.length := by
  induction is generalizing f with
  | nil => rfl
  | cons i is ih => simp [queryList, DecisionTree.depth, ih, Nat.add_comm]

/-- If every coordinate on which `f` can depend is queried, the resulting tree computes `f`. -/
theorem queryList_computes (f : (E → Bool) → Bool) (is : List E)
    (hf : ∀ x y, (∀ i ∈ is, x i = y i) → f x = f y) : Computes (queryList f is) f := by
  induction is generalizing f with
  | nil =>
    intro x
    exact hf (fun _ => false) x (by simp)
  | cons i is ih =>
    have branch (b : Bool) : Computes (queryList (fun y => f (Function.update y i b)) is)
        (fun y => f (Function.update y i b)) := by
      apply ih
      intro x y h
      apply hf
      intro j hj
      by_cases e : j = i
      · subst j
        simp
      · rw [Function.update_of_ne e, Function.update_of_ne e]
        exact h j ((List.mem_cons.mp hj).resolve_left e)
    intro x
    change (if x i then (queryList _ is).eval x else (queryList _ is).eval x) = f x
    have hx : Function.update x i (x i) = x := Function.update_eq_self _ _
    cases h : x i
    · change (queryList (fun y => f (Function.update y i false)) is).eval x = f x
      rw [branch false x]
      change f (Function.update x i false) = f x
      rw [← h, hx]
    · change (queryList (fun y => f (Function.update y i true)) is).eval x = f x
      rw [branch true x]
      change f (Function.update x i true) = f x
      rw [← h, hx]

end QueryList

/-- Querying each coordinate once gives a computing tree of depth `Fintype.card E`. -/
theorem exists_computes_depth_card [Fintype E] (f : (E → Bool) → Bool) :
    ∃ t : DecisionTree E, Computes t f ∧ t.depth = Fintype.card E := by
  classical
  let is := (Finset.univ : Finset E).toList
  have h := queryList_computes f is (fun x y h => congrArg f (funext fun i => h i (by simp [is])))
  exact ⟨queryList f is, h, (queryList_depth f is).trans (by simp [is])⟩

/-- A Boolean function on finitely many coordinates has a decision tree of finite depth. -/
theorem exists_tree_depth [Finite E] (f : (E → Bool) → Bool) :
    ∃ d : ℕ, ∃ t : DecisionTree E, Computes t f ∧ t.depth = d := by
  let _ : Fintype E := Fintype.ofFinite E
  exact ⟨Fintype.card E, exists_computes_depth_card f⟩

/-- The minimum depth of a decision tree computing `f` on the entire Boolean cube. -/
noncomputable def decisionTreeDepth [Finite E] (f : (E → Bool) → Bool) : ℕ := by
  classical exact Nat.find (exists_tree_depth f)

/-- Some tree attains the minimum depth. -/
theorem exists_tree_decisionTreeDepth [Finite E] (f : (E → Bool) → Bool) :
    ∃ t : DecisionTree E, Computes t f ∧ t.depth = decisionTreeDepth f := by
  classical exact Nat.find_spec (exists_tree_depth f)

/-- The depth of any tree computing `f` bounds the decision-tree complexity from above. -/
theorem decisionTreeDepth_le [Finite E] {f : (E → Bool) → Bool} {t : DecisionTree E}
    (h : Computes t f) : decisionTreeDepth f ≤ t.depth := by
  classical exact Nat.find_min' (exists_tree_depth f) ⟨t, h, rfl⟩

/-- The minimum depth is at most the number of coordinates. -/
theorem decisionTreeDepth_le_card [Fintype E] (f : (E → Bool) → Bool) :
    decisionTreeDepth f ≤ Fintype.card E := by
  obtain ⟨t, h, e⟩ := exists_computes_depth_card f
  rw [← e]
  exact decisionTreeDepth_le h

variable {n : ℕ}

/-- The coordinates visited by a computing tree form a certificate for that input. -/
theorem isCertificate_queried {f : BooleanFunction n} {t : DecisionTree (Fin n)}
    (ht : Computes t f) (x : BitString n) : IsCertificate f x (t.queried x) := by
  intro y h
  rw [← ht y, ← ht x]
  exact t.eval_eq_of_agree_on_queried x y h

/-- The worst-case certificate complexity is bounded by the minimum tree depth. -/
theorem certificateComplexity_le_decisionTreeDepth (f : BooleanFunction n) :
    certificateComplexity f ≤ decisionTreeDepth f := by
  obtain ⟨t, ht, e⟩ := exists_tree_decisionTreeDepth f
  rw [← e, certificateComplexity]
  exact Finset.sup_le fun x _ =>
    (certificateComplexityAt_le (isCertificate_queried ht x)).trans (t.card_queried_le_depth x)

/-- The maximum certificate complexity among inputs taking value `b`, or zero if absent. -/
def certificateComplexityFor (f : BooleanFunction n) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = b).sup (certificateComplexityAt f)

/-- If output `b` is absent, its certificate complexity is zero. -/
theorem certificateComplexityFor_eq_zero_of_absent {f : BooleanFunction n} {b : Bool}
    (h : ∀ x, f x ≠ b) : certificateComplexityFor f b = 0 := by
  simp [certificateComplexityFor, h]

/-- The worst-case certificate complexity is the maximum of the two output-specific measures. -/
theorem certificateComplexity_eq_max (f : BooleanFunction n) :
    certificateComplexity f = max (certificateComplexityFor f false)
      (certificateComplexityFor f true) := by
  have side (b : Bool) : certificateComplexityFor f b ≤ certificateComplexity f := by
    exact Finset.sup_le fun x _ => certificateComplexityAt_le_certificateComplexity f x
  refine le_antisymm ?_ (max_le (side false) (side true))
  apply Finset.sup_le
  intro x hx
  have h : certificateComplexityAt f x ≤ certificateComplexityFor f (f x) :=
    Finset.le_sup (f := certificateComplexityAt f) (Finset.mem_filter.mpr ⟨hx, rfl⟩)
  cases e : f x
  · exact (e ▸ h).trans (le_max_left ..)
  · exact (e ▸ h).trans (le_max_right ..)

open MvPolynomial

/-- Two real polynomials of degree at most one in each variable are equal if they agree at
all points of the Boolean cube. In particular the multilinear representation of a Boolean
function, and therefore its total degree, is unique. -/
theorem multilinear_eq_of_eval_on_cube (p q : MvPolynomial (Fin n) ℝ)
    (hp : ∀ i, p.degreeOf i ≤ 1) (hq : ∀ i, q.degreeOf i ≤ 1)
    (he : ∀ x : BitString n, eval (fun i => bit ℝ (x i)) p = eval (fun i => bit ℝ (x i)) q) :
    p = q := by
  classical
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset (S := fun _ => {0, 1})
  · intro i
    have hd := (degreeOf_sub_le i p q).trans (max_le (hp i) (hq i))
    simpa using Nat.lt_succ_of_le hd
  · intro a ha
    let x : BitString n := fun i => decide (a i = 1)
    have e : (fun i => bit ℝ (x i)) = a := by
      funext i
      rcases Finset.mem_insert.mp (ha i) with h | h
      · simp [x, h, bit]
      · have hi : a i = 1 := Finset.mem_singleton.mp h
        simp [x, hi, bit]
    rw [map_sub, ← e, he x, sub_self]

end Cslib.QueryComplexity
