/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.DOO
public import Mathlib.Order.WithBot

/-!
# Simultaneous optimistic optimization (SOO)

SOO maximizes a function `f : X → ℝ` with a hierarchical partition `P` of `X` and a depth function
`hmax : ℕ → ℕ`, without the semi-metric and the diameters that DOO uses. With budget `n`, it starts
from the exploration tree `T = {(0, 0)}` and the number of expansions `t = 0`, and repeats sweeps
until `t = n`. A sweep sets `v_max = -∞` and `h_top = min (depth T) (hmax t)`, for the current `T`
and `t`, and visits the depths `h = 0, 1, …, h_top` in this order: if `T` has a leaf of depth `h`
whose value is at least `v_max`, it expands a leaf of depth `h` of largest value, sets `v_max` to
that value and `t` to `t + 1`, and stops the sweep and the algorithm if `t = n`. SOO then returns
the center of a node of `T` of largest value.

## Main definitions

* `HierarchicalPartition.SOOSweep`, `HierarchicalPartition.SOORunFrom`: a sweep, and the rest of a
  run from the start of a sweep, for given expanded nodes `e : ℕ → Node K`.
* `HierarchicalPartition.IsSOORun P f hmax n e r`: the nodes `e 0`, …, `e (n - 1)` expanded and the
  node `r` returned follow the rules of SOO with budget `n`.

## Main statements

* `HierarchicalPartition.IsSOORun.isLeaf`, `HierarchicalPartition.IsSOORun.isExplorationTreeAfter`:
  in a run, each `e t`, `t < n`, is a leaf of the tree `T_t` after `t` expansions, so each `T_t`,
  `t ≤ n`, is an exploration tree after `t` expansions.
* `HierarchicalPartition.SOORunFrom.exists_isSOORun`: given a run reaching `n` expansions, a
  returned node exists; this does not assert that every depth function and budget admit such a
  run.
* `HierarchicalPartition.SOOSweep.fst_lt_fst`, `HierarchicalPartition.SOOSweep.value_le_value`:
  within a sweep, the expanded nodes have increasing depths and nondecreasing values.

## Implementation notes

A run is given by its expanded nodes `e : ℕ → Node K`, which determine the trees
`T_t = expansionTrees e t`, and its returned node `r`; the returned point is `P.center r.1 r.2`.
Only `e 0`, …, `e (n - 1)` matter for a run with budget `n`. Ties are arbitrary, so a run is a
predicate, and results on SOO hold for every run. The sweeps are not recorded: they are determined
by `e`, and `SOORunFrom` and `SOOSweep` describe them by induction, one sweep, then one depth, at a
time. `SOOSweep … htop i h v j` says that a sweep with range of depths `0, …, htop`, which reaches
the depth `h` at time `i` (after `i` expansions) with `v_max = v`, ends at time `j`; `v` lies in
`WithBot ℝ`, where `⊥` is `-∞`. Before the `n`-th expansion, at a depth `h ≤ htop` that it visits,
the sweep either expands `e i`, a leaf of depth `h` of `T_i` of largest value, at least `v`, or
expands nothing, when every leaf of depth `h` of `T_i` has a value below `v`, in particular when
there is none; once the `n`-th expansion has taken place, it stops at once. The time `t` counts
the expansions performed, from `0`; the sources count it from `1`.

## References

* R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its
  smoothness*, Advances in Neural Information Processing Systems 24 (NeurIPS 2011), Section 4.1
  and Figure 2.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 4.1 and Figure 4.1.
-/

@[expose] public section

open Set

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} {K : ℕ}

namespace HierarchicalPartition

variable (P : HierarchicalPartition X K)

/- One sweep of SOO with budget `n`, expanded nodes `e` and range of depths `0, …, htop`:
`P.SOOSweep f n e htop i h v j` says that the sweep, which reaches the depth `h` at time `i`, after
`i` expansions, with the tree `expansionTrees e i` and `v_max = v` (`⊥` is `-∞`), ends at time
`j`. Before the `n`-th expansion (`i < n`) it visits the depth `h`, or ends after `htop`; once the
`n`-th expansion has taken place (`i = n`), it only stops, so `j ≤ n` (`le_budget`). -/
inductive SOOSweep (f : X → ℝ) (n : ℕ) (e : ℕ → Node K) (htop : ℕ) :
    ℕ → ℕ → WithBot ℝ → ℕ → Prop
  /- Before the `n`-th expansion, the depths `0, …, htop` have all been visited: the sweep ends. -/
  | done {i h : ℕ} {v : WithBot ℝ} : i < n → htop < h → SOOSweep f n e htop i h v i
  /- The `n`-th expansion has taken place: the sweep and the run stop. -/
  | stop {h : ℕ} {v : WithBot ℝ} : SOOSweep f n e htop n h v n
  /- Before the `n`-th expansion, every leaf of depth `h` has a value below `v_max`, in particular
  when there is none: the sweep expands nothing at depth `h`. -/
  | skip {i h : ℕ} {v : WithBot ℝ} {j : ℕ} : i < n → h ≤ htop →
      (∀ m, IsLeaf (expansionTrees e i) m → m.1 = h → (f (P.center m.1 m.2) : WithBot ℝ) < v) →
      SOOSweep f n e htop i (h + 1) v j → SOOSweep f n e htop i h v j
  /- Before the `n`-th expansion, the sweep expands `e i`, a leaf of depth `h` of largest value
  among the leaves of depth `h`, whose value is at least `v_max`, and sets `v_max` to its value. -/
  | expand {i h : ℕ} {v : WithBot ℝ} {j : ℕ} : i < n → h ≤ htop →
      IsLeaf (expansionTrees e i) (e i) → (e i).1 = h →
      (∀ m, IsLeaf (expansionTrees e i) m → m.1 = h →
        f (P.center m.1 m.2) ≤ f (P.center (e i).1 (e i).2)) →
      v ≤ f (P.center (e i).1 (e i).2) →
      SOOSweep f n e htop (i + 1) (h + 1) (f (P.center (e i).1 (e i).2)) j →
      SOOSweep f n e htop i h v j

/- The rest of a run of SOO with budget `n`, expanded nodes `e` and depth function `hmax`, from the
start of a sweep at time `i`: `P.SOORunFrom f hmax n e i` says that the sweeps from time `i` on
reach `n` expansions. Each sweep starts at depth `0` with `v_max = -∞` and the range of depths
`0, …, min (depth T_i) (hmax i)`, fixed for the current tree `T_i = expansionTrees e i` and time
`i`. -/
inductive SOORunFrom (f : X → ℝ) (hmax : ℕ → ℕ) (n : ℕ) (e : ℕ → Node K) : ℕ → Prop
  /- `n` expansions have taken place: the run stops. -/
  | finish : SOORunFrom f hmax n e n
  /- A sweep from time `i < n` to time `j`, then the rest of the run from time `j`. -/
  | sweep {i j : ℕ} : i < n →
      P.SOOSweep f n e (min (depth (expansionTrees e i)) (hmax i)) i 0 ⊥ j →
      SOORunFrom f hmax n e j → SOORunFrom f hmax n e i

/-- **Simultaneous optimistic optimization (SOO).** Let `P` be a hierarchical partition of a type
`X` with branching factor `K`, with cells `X_{h,i} = P.cell h i` and centers
`x_{h,i} = P.center h i`, let `f : X → ℝ`, and let `hmax : ℕ → ℕ`, the *depth function*; the value
of a node `(h, i)` is `f(x_{h,i})`. SOO with budget `n ≥ 1` starts from the exploration tree
`T = {(0, 0)}` and the number of expansions `t = 0`, and repeats *sweeps* until `t = n`. A sweep
does the following.

1. Set `v_max = -∞` and `h_top = min (depth T) (hmax t)`, for the current `T` and `t` (`depth T` is
   the largest depth of a node of `T`).
2. For `h = 0, 1, …, h_top`, in this order: if `T` has leaves of depth `h`, choose one, `(h, i)`,
   whose value `f(x_{h,i})` is the largest among them; if `f(x_{h,i}) ≥ v_max`, expand it, set
   `v_max = f(x_{h,i})` and `t = t + 1`, and stop the sweep and the algorithm if `t = n`.

SOO then returns `x(n) = x_{h,i}` for a node `(h, i)` of `T` whose value `f(x_{h,i})` is the largest
among the nodes of `T`. Ties are broken arbitrarily: a run of SOO with budget `n` is any sequence of
choices that follows these rules and performs `n` expansions, and the results on SOO hold for every
run. SOO uses neither a semi-metric nor the diameters of the cells.

`P.IsSOORun f hmax n e r`: `e 0, e 1, …, e (n - 1)` are the nodes that a run of SOO with budget `n`
expands, in this order, so that its tree after `t` expansions is `expansionTrees e t`, obtained
from `{(0, 0)}` by expanding `e 0, …, e (t - 1)` in turn, and `r` is the node of the final tree
`expansionTrees e n` whose center `x(n) = P.center r.1 r.2` it returns. The sweeps are those of
`SOORunFrom` and `SOOSweep`, with `v_max` in `WithBot ℝ` and `⊥` for `-∞`; at each depth `h` that a
sweep visits, either it expands a leaf of depth `h` of largest value whose value is at least
`v_max`, or every leaf of depth `h` has a value below `v_max`, in particular when there is none, and
it expands nothing. Only `e 0, …, e (n - 1)` matter.

Here `t` is the number of expansions performed, and `n` is the number of expansions, as in the
analysis of the sources; the sources count `t` from `1` and return when `t = n`. As in their
pseudo-code (`for h = 0 to min(depth(T_t), h_max(t))`), the range of depths of a sweep is fixed when
the sweep starts.

SOO is defined for a budget `n ≥ 1`; this definition is stated for every `n : ℕ`, as an extension:
for `n = 0` a run makes no sweep and returns the root `(0, 0)`. -/
def IsSOORun (f : X → ℝ) (hmax : ℕ → ℕ) (n : ℕ) (e : ℕ → Node K) (r : Node K) : Prop :=
  P.SOORunFrom f hmax n e 0 ∧ r ∈ expansionTrees e n ∧
    ∀ m ∈ expansionTrees e n, f (P.center m.1 m.2) ≤ f (P.center r.1 r.2)

variable {P} {f : X → ℝ} {hmax : ℕ → ℕ} {n : ℕ} {e : ℕ → Node K}

namespace SOOSweep

variable {htop i h : ℕ} {v : WithBot ℝ} {j : ℕ}

/- A sweep does not go back in time. -/
theorem le (hs : P.SOOSweep f n e htop i h v j) : i ≤ j := by
  induction hs with
  | done => exact le_rfl
  | stop => exact le_rfl
  | skip _ _ _ _ ih => exact ih
  | expand _ _ _ _ _ _ _ ih => exact (Nat.le_succ _).trans ih

/- A sweep ends at or before the `n`-th expansion. -/
theorem le_budget (hs : P.SOOSweep f n e htop i h v j) : j ≤ n := by
  induction hs with
  | done hin => exact hin.le
  | stop => exact le_rfl
  | skip _ _ _ _ ih => exact ih
  | expand _ _ _ _ _ _ _ ih => exact ih

/- Once the `n`-th expansion has taken place, a sweep only stops. -/
theorem eq_of_budget (hs : P.SOOSweep f n e htop n h v j) : j = n :=
  le_antisymm hs.le_budget hs.le

/- Each node that a sweep expands is a leaf of the tree at the time of its expansion. -/
theorem isLeaf (hs : P.SOOSweep f n e htop i h v j) {s : ℕ} (his : i ≤ s) (hsj : s < j) :
    IsLeaf (expansionTrees e s) (e s) := by
  induction hs with
  | done => omega
  | stop => omega
  | skip _ _ _ _ ih => exact ih his hsj
  | @expand i _ _ _ _ _ hleaf _ _ _ _ ih =>
    rcases Nat.eq_or_lt_of_le his with rfl | his
    · exact hleaf
    · exact ih his hsj

/- Each node that a sweep expands after visiting the depth `h` with `v_max = v` has depth at least
`h` and at most `htop`, and value at least `v`. -/
theorem le_fst_and_le (hs : P.SOOSweep f n e htop i h v j) {s : ℕ} (his : i ≤ s) (hsj : s < j) :
    h ≤ (e s).1 ∧ (e s).1 ≤ htop ∧ v ≤ f (P.center (e s).1 (e s).2) := by
  induction hs with
  | done => omega
  | stop => omega
  | skip _ _ _ _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih his hsj
    exact ⟨by omega, h₂, h₃⟩
  | @expand i _ v _ _ hle _ hfst _ hv hs ih =>
    rcases Nat.eq_or_lt_of_le his with rfl | his
    · exact ⟨hfst.ge, hfst ▸ hle, hv⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih his hsj
      exact ⟨by omega, h₂, hv.trans h₃⟩

/- Within a sweep, the expanded nodes have increasing depths. -/
theorem fst_lt_fst (hs : P.SOOSweep f n e htop i h v j) {s s' : ℕ} (his : i ≤ s) (hss' : s < s')
    (hs'j : s' < j) : (e s).1 < (e s').1 := by
  induction hs with
  | done => omega
  | stop => omega
  | skip _ _ _ _ ih => exact ih his hs'j
  | @expand i _ _ _ _ _ _ hfst _ _ hs ih =>
    rcases Nat.eq_or_lt_of_le his with rfl | his
    · have := (hs.le_fst_and_le (s := s') (by omega) hs'j).1
      omega
    · exact ih his hs'j

/- Within a sweep, the expanded nodes have nondecreasing values. -/
theorem value_le_value (hs : P.SOOSweep f n e htop i h v j) {s s' : ℕ} (his : i ≤ s)
    (hss' : s < s') (hs'j : s' < j) :
    f (P.center (e s).1 (e s).2) ≤ f (P.center (e s').1 (e s').2) := by
  induction hs with
  | done => omega
  | stop => omega
  | skip _ _ _ _ ih => exact ih his hs'j
  | @expand i _ _ _ _ _ _ _ _ _ hs ih =>
    rcases Nat.eq_or_lt_of_le his with rfl | his
    · exact WithBot.coe_le_coe.1 (hs.le_fst_and_le (s := s') (by omega) hs'j).2.2
    · exact ih his hs'j

end SOOSweep

namespace SOORunFrom

variable {i : ℕ}

/- A run from time `i ≤ n` makes the expansions from time `i` to time `n`, each of a leaf of the
tree at the time of its expansion. -/
theorem isLeaf (hr : P.SOORunFrom f hmax n e i) {s : ℕ} (his : i ≤ s) (hsn : s < n) :
    IsLeaf (expansionTrees e s) (e s) := by
  induction hr with
  | finish => omega
  | @sweep i j hin hs _ ih =>
    by_cases hsj : s < j
    · exact hs.isLeaf his hsj
    · exact ih (by omega)

/- Given a run reaching `n` expansions (`SOORunFrom … 0`), a returned node exists, as the final
tree is a finite nonempty set of nodes. This does not assert that every depth function and budget
admit a run reaching `n` expansions. -/
theorem exists_isSOORun (hr : P.SOORunFrom f hmax n e 0) : ∃ r, P.IsSOORun f hmax n e r := by
  have hT : IsExplorationTreeAfter n (expansionTrees e n) :=
    isExplorationTreeAfter_expansionTrees fun s hs ↦ hr.isLeaf (Nat.zero_le s) hs
  obtain ⟨r, hr', hmax'⟩ :=
    Set.exists_max_image (expansionTrees e n) (fun m ↦ f (P.center m.1 m.2)) hT.finite hT.nonempty
  exact ⟨r, hr, hr', hmax'⟩

end SOORunFrom

namespace IsSOORun

variable {r : Node K}

theorem runFrom (h : P.IsSOORun f hmax n e r) : P.SOORunFrom f hmax n e 0 := h.1

theorem mem (h : P.IsSOORun f hmax n e r) : r ∈ expansionTrees e n := h.2.1

theorem value_le (h : P.IsSOORun f hmax n e r) {m : Node K} (hm : m ∈ expansionTrees e n) :
    f (P.center m.1 m.2) ≤ f (P.center r.1 r.2) :=
  h.2.2 m hm

/- In a run, each expanded node `e t`, `t < n`, is a leaf of the tree after `t` expansions. -/
theorem isLeaf (h : P.IsSOORun f hmax n e r) {t : ℕ} (ht : t < n) :
    IsLeaf (expansionTrees e t) (e t) :=
  h.runFrom.isLeaf (Nat.zero_le t) ht

/- In a run, the tree after `t ≤ n` expansions is an exploration tree after `t` expansions. -/
theorem isExplorationTreeAfter (h : P.IsSOORun f hmax n e r) {t : ℕ} (ht : t ≤ n) :
    IsExplorationTreeAfter t (expansionTrees e t) :=
  isExplorationTreeAfter_expansionTrees fun _ hs ↦ h.isLeaf (hs.trans_le ht)

end IsSOORun

end HierarchicalPartition

end Cslib.MachineLearning.OptimisticOptimization
