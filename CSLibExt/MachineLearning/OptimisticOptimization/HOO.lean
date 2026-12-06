/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.ExplorationTree
public import CSLibExt.MachineLearning.OptimisticOptimization.NoisyEvaluations
public import CSLibExt.MachineLearning.OptimisticOptimization.TreeOfCoverings
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Hierarchical optimistic optimization (HOO)

HOO (Bubeck, Munos, Stoltz and Szepesvári, Algorithm 1) optimizes a function observed through
noisy evaluations (`NoisyEvaluations`) on a measurable space `X` with a tree of coverings
(`TreeOfCoverings`). It plays one node `(h, i)` of the infinite binary tree per round and keeps
the finite set `𝒯_n` of the nodes played in the first `n` rounds, with the root. For a node
`(h, i)` it counts the rounds `T_{h,i}(n)` whose node is a descendant of `(h, i)`, averages their
rewards into `μ̂_{h,i}(n)`, and forms the U-value
`U_{h,i}(n) = μ̂_{h,i}(n) + (2 log n / T_{h,i}(n)) ^ (1/2) + ν₁ ρ ^ h`, `+∞` when
`T_{h,i}(n) = 0`, and the B-value
`B_{h,i}(n) = min {U_{h,i}(n), max {B_{h+1,2i}(n), B_{h+1,2i+1}(n)}}` on `𝒯_n`, `+∞` outside.
In round `n + 1` it goes down from the root to the child of larger B-value `B(n)` as long as the
current node is in `𝒯_n`, a tie-breaking rule choosing between children of equal B-value; it
plays the first node outside `𝒯_n`, draws the point of the round from a point kernel concentrated
on the region of that node, and adds the node to `𝒯_n`.

## Main definitions

* `HOO.count`, `HOO.mean`, `HOO.uValue`: the number of plays `T_{h,i}(n)`, the average reward
  `μ̂_{h,i}(n)` and the U-value `U_{h,i}(n)` below a node, for any nodes and rewards of the first
  `n` rounds.
* `HOO.bValue S u`: the B-values for a finite set `S` of nodes and values `u`.
* `HOO.hooNode ν₁ ρ τ t y`: the node HOO plays in round `t + 1` after the rewards `y` of the first
  `t` rounds, with the tie-breaking rule `τ t` of that round; `HOO.nodes ν₁ ρ τ y` lists the nodes
  of the first `n` rounds.
* `HOO.PointKernels T`: point kernels, which map a history and a node to a probability measure
  giving mass `1` to the region of the node.
* `HOO.hoo T ν₁ ρ τ κ`: HOO, as the law of the point of each round given the history.

## Main statements

* `HOO.exists_strategy_kernel_eq_hoo`: HOO is a strategy (`Strategy`) of the model of noisy
  evaluations, `HOO.hooStrategy`.
* `HOO.hooNode_injective`: each node is played at most once.
* `HOO.exists_parent_mem_tree`: every node of `𝒯_n` other than the root has its parent in `𝒯_n`.
* `HOO.hooBValue_le_nextChild`: along the path followed in a round, the B-values do not decrease.

## Conventions

Nodes are the pairs `(h, i)`, `i : Fin (2 ^ h)` (`Node 2`), with indices counted from `0` as in
`TreeOfCoverings`: the source's node `(h, i)` is `(h, i - 1)` here, its root `(0, 1)` is
`(0, 0)`, and its children `(h + 1, 2 i - 1)` and `(h + 1, 2 i)` are `Node.child _ 0` and
`Node.child _ 1`. Rounds are counted from `0`: `hooNode ν₁ ρ τ t` is the node of the source's
round `t + 1`, a function of the rewards of rounds `1, …, t`. The nodes played depend only on the
past rewards, not on the points evaluated. The source breaks ties with a fair coin at each tie and
lets the point of each round be any point of the region of the node played; here the tie-breaking
rules `τ : ℕ → Node 2 → Fin 2`, one for each round, and the point kernels are parameters, and every
result holds for all of them. The source's run, with a fair coin at each tie, is the run with the
tie-breaking rules given by coins drawn in advance, one for each round and node (`HOO.coinRun`,
in `HOORandomTies`); the law of a run with given rules is in general not that of the source's run.
Point kernels exist only when the regions are nonempty. The definitions take any real `ν₁`, `ρ` and
rewards; the source takes `ν₁ > 0`, `0 < ρ < 1` and rewards in `[0, 1]`. The average reward is `0`
when no round counts, a value the U-value never uses.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Section 3, Algorithm 1 and equation (3).
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 3.4.2.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.OptimisticOptimization

namespace HOO

/-! ### Descendants of a node -/

/- `IsDesc a b`: the node `b` is a descendant of the node `a`. -/
def IsDesc (a b : Node 2) : Prop := TreeOfCoverings.IsDescendant a.1 a.2 b.1 b.2

theorem isDescendant_iff_div {h g : ℕ} {i : Fin (2 ^ h)} {j : Fin (2 ^ g)} :
    TreeOfCoverings.IsDescendant h i g j ↔ h ≤ g ∧ (j : ℕ) / 2 ^ (g - h) = i := by
  constructor
  · intro hd
    induction hd with
    | refl => simp
    | @left g j _ ih =>
      obtain ⟨hle, hdiv⟩ := ih
      refine ⟨hle.trans g.le_succ, ?_⟩
      change 2 * (j : ℕ) / 2 ^ (g + 1 - h) = i
      rw [Nat.succ_sub hle, pow_succ, ← hdiv, Nat.mul_comm (2 ^ (g - h)) 2,
        Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
    | @right g j _ ih =>
      obtain ⟨hle, hdiv⟩ := ih
      refine ⟨hle.trans g.le_succ, ?_⟩
      change (2 * (j : ℕ) + 1) / 2 ^ (g + 1 - h) = i
      rw [Nat.succ_sub hle, pow_succ, ← hdiv, Nat.mul_comm (2 ^ (g - h)) 2,
        ← Nat.div_div_eq_div_mul]
      congr 1
      omega
  · intro ⟨hle, hdiv⟩
    induction g with
    | zero =>
      obtain rfl : h = 0 := Nat.le_zero.1 hle
      have : j = i := Fin.ext (by
        have hj : (j : ℕ) < 1 := j.isLt
        have hi : (i : ℕ) < 1 := i.isLt
        omega)
      subst this
      exact .refl
    | succ g ih =>
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · have hle' : h ≤ g := Nat.lt_succ_iff.1 hlt
        have hp : (j : ℕ) / 2 < 2 ^ g :=
          Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.isLt)
        have hd := ih (j := ⟨(j : ℕ) / 2, hp⟩) hle' (by
          simp only
          rw [Nat.div_div_eq_div_mul, ← pow_succ', show g - h + 1 = g + 1 - h by omega]
          exact hdiv)
        rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h0 | h1
        · have hj : j = ⟨2 * ((j : ℕ) / 2), TreeOfCoverings.two_mul_lt ⟨(j : ℕ) / 2, hp⟩⟩ :=
            Fin.ext (by simp only; omega)
          rw [hj]
          exact .left hd
        · have hj : j = ⟨2 * ((j : ℕ) / 2) + 1,
              TreeOfCoverings.two_mul_add_one_lt ⟨(j : ℕ) / 2, hp⟩⟩ :=
            Fin.ext (by simp only; omega)
          rw [hj]
          exact .right hd
      · have : j = i := Fin.ext (by simpa using hdiv)
        subst this
        exact .refl

instance (a b : Node 2) : Decidable (IsDesc a b) :=
  decidable_of_iff _ isDescendant_iff_div.symm

theorem isDesc_refl (a : Node 2) : IsDesc a a := .refl

theorem isDesc_child (a : Node 2) (k : Fin 2) : IsDesc a (a.child k) := by
  rw [IsDesc, isDescendant_iff_div]
  refine ⟨Nat.le_succ _, ?_⟩
  simp only [Node.child, Nat.add_sub_cancel_left, pow_one]
  omega

theorem isDesc_trans {a b c : Node 2} (hab : IsDesc a b) (hbc : IsDesc b c) : IsDesc a c := by
  rw [IsDesc, isDescendant_iff_div] at *
  obtain ⟨h1, e1⟩ := hab
  obtain ⟨h2, e2⟩ := hbc
  refine ⟨h1.trans h2, ?_⟩
  rw [← e1, ← e2, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  omega

theorem depth_le_of_isDesc {a b : Node 2} (h : IsDesc a b) : a.1 ≤ b.1 :=
  (isDescendant_iff_div.1 h).1

theorem isDesc_root (b : Node 2) : IsDesc Node.root b := by
  rw [IsDesc, isDescendant_iff_div]
  refine ⟨Nat.zero_le _, ?_⟩
  simp only [Node.root, Nat.sub_zero]
  exact Nat.div_eq_of_lt b.2.isLt

/-! ### Ancestors of a node -/

/- Two ancestors of a node with the same depth are equal. -/
theorem eq_of_isDesc_of_isDesc {a a' b : Node 2} (ha : IsDesc a b) (ha' : IsDesc a' b)
    (h : a.1 = a'.1) : a = a' := by
  rw [IsDesc, isDescendant_iff_div] at ha ha'
  rw [Node.ext_iff']
  refine ⟨h, ?_⟩
  rw [← ha.2, ← ha'.2, h]

/- Of two ancestors of a node, the shallower one is an ancestor of the other. -/
theorem isDesc_of_isDesc_of_isDesc {a a' b : Node 2} (ha : IsDesc a b) (ha' : IsDesc a' b)
    (h : a.1 ≤ a'.1) : IsDesc a a' := by
  rw [IsDesc, isDescendant_iff_div] at ha ha' ⊢
  refine ⟨h, ?_⟩
  rw [← ha'.2, Nat.div_div_eq_div_mul, ← pow_add, ← ha.2]
  congr 2
  have := ha'.1
  omega

theorem isDesc_antisymm {a b : Node 2} (hab : IsDesc a b) (hba : IsDesc b a) : a = b :=
  eq_of_isDesc_of_isDesc hab (isDesc_refl b)
    (le_antisymm (depth_le_of_isDesc hab) (depth_le_of_isDesc hba))

/- A descendant of a node other than the node itself descends from one of its children. -/
theorem exists_child_isDesc {a b : Node 2} (h : IsDesc a b) (hne : a ≠ b) :
    ∃ k : Fin 2, IsDesc (a.child k) b := by
  rcases TreeOfCoverings.isDescendant_iff.1 h with e | e | e
  · exact absurd e.symm hne
  · refine ⟨0, ?_⟩
    have : a.child 0 = ⟨a.1 + 1, ⟨2 * a.2, TreeOfCoverings.two_mul_lt a.2⟩⟩ := by
      rw [Node.ext_iff']
      simp [Node.child]
    rw [this]
    exact e
  · refine ⟨1, ?_⟩
    have : a.child 1 = ⟨a.1 + 1, ⟨2 * a.2 + 1, TreeOfCoverings.two_mul_add_one_lt a.2⟩⟩ := by
      rw [Node.ext_iff']
      simp [Node.child]
    rw [this]
    exact e

/-! ### Plays, average rewards, U-values and B-values -/

variable {n : ℕ}

/-- **Number of plays below a node.** Let `(H_t, I_t)`, `t ≥ 1`, be a sequence of nodes `(h, i)`,
`h ≥ 0` and `1 ≤ i ≤ 2 ^ h`, of the infinite binary tree, whose nodes are those of every tree of
coverings (`TreeOfCoverings`), the nodes played in the rounds `t = 1, 2, …`. For a node `(h, i)` and
`n ≥ 0`, the number of plays below `(h, i)` up to round `n`, `T_{h,i}(n)`, is the number of rounds
`t` with `1 ≤ t ≤ n` whose node `(H_t, I_t)` is a descendant of `(h, i)`
(`TreeOfCoverings.IsDescendant`).

In Lean, `count ns a` reads the nodes of the rounds `1, …, n`, the only ones `T_{h,i}(n)` depends
on, as `ns : Fin n → Node 2`. Rounds and indices are counted from `0`: `ns t` is the node
`(H_{t+1}, I_{t+1})`, and the source's node `(h, i)` is the node `(h, i - 1)` of `Node 2`. -/
def count (ns : Fin n → Node 2) (a : Node 2) : ℕ :=
  (univ.filter fun t ↦ IsDesc a (ns t)).card

/-- **Average reward below a node.** Let `(H_t, I_t)`, `t ≥ 1`, be a sequence of nodes `(h, i)`,
`h ≥ 0` and `1 ≤ i ≤ 2 ^ h`, of the infinite binary tree, whose nodes are those of every tree of
coverings (`TreeOfCoverings`), and `Y_t ∈ ℝ`, `t ≥ 1`, a sequence of rewards. For a node `(h, i)`
and `n ≥ 0` such that the number of plays below `(h, i)` up to round `n` (`count`) satisfies
`T_{h,i}(n) ≥ 1`, the average reward below `(h, i)` up to round `n` is
`μ̂_{h,i}(n) = (1 / T_{h,i}(n)) ∑_{t ∈ R} Y_t`, where `R` is the set of rounds `t` with `1 ≤ t ≤ n`
whose node `(H_t, I_t)` is a descendant of `(h, i)` (`TreeOfCoverings.IsDescendant`). When
`T_{h,i}(n) = 0`, the same formula, with an empty sum and the convention `x / 0 = 0`, gives
`μ̂_{h,i}(n) = 0`.

The U-value (`uValue`) never uses the value `0` at `T_{h,i}(n) = 0`, where the source leaves
`μ̂_{h,i}(n)` undefined. The source takes the rewards in `[0, 1]`, a special case. In Lean,
`mean ns ys a` reads the nodes and the rewards of the rounds `1, …, n` as `ns : Fin n → Node 2` and
`ys : Fin n → ℝ`. Rounds and indices are counted from `0`: `ns t` and `ys t` are
`(H_{t+1}, I_{t+1})` and `Y_{t+1}`, and the source's node `(h, i)` is the node `(h, i - 1)` of
`Node 2`. -/
noncomputable def mean (ns : Fin n → Node 2) (ys : Fin n → ℝ) (a : Node 2) : ℝ :=
  (∑ t ∈ univ.filter fun t ↦ IsDesc a (ns t), ys t) / count ns a

/-- **U-value of a node.** Let `ν₁` and `ρ` be real numbers, let `(H_t, I_t)`, `t ≥ 1`, be a
sequence of nodes `(h, i)`, `h ≥ 0` and `1 ≤ i ≤ 2 ^ h`, of the infinite binary tree, whose nodes
are those of every tree of coverings (`TreeOfCoverings`), and `Y_t ∈ ℝ`, `t ≥ 1`, a sequence of
rewards, with the numbers of plays `T_{h,i}(n)` (`count`) and the average rewards `μ̂_{h,i}(n)`
(`mean`) below the nodes. The U-value of a node `(h, i)` at the end of round `n ≥ 0` is the element
of `ℝ ∪ {+∞}` `U_{h,i}(n) = μ̂_{h,i}(n) + (2 log n / T_{h,i}(n)) ^ (1/2) + ν₁ ρ ^ h` if
`T_{h,i}(n) ≥ 1`, and `U_{h,i}(n) = +∞` otherwise, where `log` is the natural logarithm, which is
defined at `n` as `T_{h,i}(n) ≥ 1` forces `n ≥ 1`, and the power `1/2` and `ρ ^ h` are real powers.

As `h` is a natural number, `ρ ^ h` is the `h`-th power of `ρ`. The source takes `ν₁ > 0`,
`0 < ρ < 1` and the rewards in `[0, 1]`, a special case. In Lean, `uValue ν₁ ρ ns ys a` reads the
nodes and the rewards of the rounds `1, …, n` as `ns : Fin n → Node 2` and `ys : Fin n → ℝ`; it lies
in `EReal`, `+∞` being `⊤`, and is never `⊥`. The real powers are `Real.rpow`. Rounds and indices
are counted from `0`, as for `count` and `mean`, and the depth of the node `a` is `a.1`. -/
noncomputable def uValue (ν₁ ρ : ℝ) (ns : Fin n → Node 2) (ys : Fin n → ℝ) (a : Node 2) :
    EReal :=
  if count ns a = 0 then ⊤ else
    ((mean ns ys a + Real.rpow (2 * Real.log n / count ns a) (1 / 2) + ν₁ * Real.rpow ρ a.1 : ℝ) :
      EReal)

/- A node of a finite set of nodes has depth at most the depth of the set. -/
theorem le_depth_coe {S : Finset (Node 2)} {a : Node 2} (h : a ∈ S) :
    a.1 ≤ depth (S : Set (Node 2)) :=
  le_depth S.finite_toSet (Finset.mem_coe.2 h)

/-- **B-value of a node.** Consider the nodes `(h, i)`, `h ≥ 0` and `1 ≤ i ≤ 2 ^ h`, of the infinite
binary tree, whose nodes are those of every tree of coverings (`TreeOfCoverings`), the children of
`(h, i)` being `(h + 1, 2i - 1)` and `(h + 1, 2i)`. Let `𝒯` be a finite set of nodes and let `u`
give every node `(h, i)` a value `u_{h,i}` in the extended real line `[-∞, +∞]`. The B-values for
`𝒯` and `u` are `B_{h,i} = min {u_{h,i}, max {B_{h+1,2i-1}, B_{h+1,2i}}}` if `(h, i) ∈ 𝒯`, and
`B_{h,i} = +∞` otherwise. If `𝒯` is empty, `B_{h,i} = +∞` for every node. If `𝒯` is nonempty, the
B-values of the nodes of `𝒯` are defined by induction on the depth, from the largest depth of a node
of `𝒯`, the maximum of the nonempty finite set of these depths (`Finset.max'`), downward, the
children of a node of that largest depth not being in `𝒯`.

The source computes the B-values from U-values, which lie in `ℝ ∪ {+∞}`, a special case. In Lean,
`𝒯 : Finset (Node 2)` and `u : Node 2 → EReal`; `+∞` is `⊤` and `-∞` is `⊥`, and `bValue_eq` is the
equation above. The recursion decreases the largest depth of a node of `𝒯` plus one, minus the depth
of the current node; for an empty `𝒯` the largest depth is read as `0`, a value no B-value depends
on. Indices are counted from `0`: the source's node `(h, i)` is the node `(h, i - 1)` of `Node 2`,
and its children `(h + 1, 2i - 1)` and `(h + 1, 2i)` are `Node.child _ 0` and `Node.child _ 1`. -/
noncomputable def bValue (S : Finset (Node 2)) (u : Node 2 → EReal) (a : Node 2) : EReal :=
  if a ∈ S then min (u a) (max (bValue S u (a.child 0)) (bValue S u (a.child 1))) else ⊤
termination_by (if h : S.Nonempty then (S.image Sigma.fst).max' (h.image _) else 0) + 1 - a.1
decreasing_by
  all_goals
    have hne : S.Nonempty := ⟨a, ‹a ∈ S›⟩
    rw [dite_eq_left hne]
    have := (S.image Sigma.fst).le_max' a.1 (Finset.mem_image_of_mem _ ‹a ∈ S›)
    simp only [Node.fst_child]
    omega

theorem bValue_eq (S : Finset (Node 2)) (u : Node 2 → EReal) (a : Node 2) :
    bValue S u a =
      if a ∈ S then min (u a) (max (bValue S u (a.child 0)) (bValue S u (a.child 1)))
      else ⊤ := by
  rw [bValue]

theorem bValue_of_not_mem {S : Finset (Node 2)} (u : Node 2 → EReal) {a : Node 2}
    (h : a ∉ S) : bValue S u a = ⊤ := by
  rw [bValue_eq]
  simp only [h, ↓reduceIte]

theorem bValue_of_mem {S : Finset (Node 2)} (u : Node 2 → EReal) {a : Node 2} (h : a ∈ S) :
    bValue S u a = min (u a) (max (bValue S u (a.child 0)) (bValue S u (a.child 1))) := by
  rw [bValue_eq]
  simp only [h, ↓reduceIte]

/-! ### The descent of HOO -/

/- The child to which HOO moves from `a`: the child of larger value, the child `τ a` on a tie. -/
noncomputable def nextChild (τ : Node 2 → Fin 2) (B : Node 2 → EReal) (a : Node 2) : Node 2 :=
  if B (a.child 1) < B (a.child 0) then a.child 0
  else if B (a.child 0) < B (a.child 1) then a.child 1 else a.child (τ a)

theorem exists_nextChild_eq (τ : Node 2 → Fin 2) (B : Node 2 → EReal) (a : Node 2) :
    ∃ k, nextChild τ B a = a.child k := by
  unfold nextChild
  split_ifs
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨τ a, rfl⟩]

theorem fst_nextChild (τ : Node 2 → Fin 2) (B : Node 2 → EReal) (a : Node 2) :
    (nextChild τ B a).1 = a.1 + 1 := by
  obtain ⟨k, hk⟩ := exists_nextChild_eq τ B a
  rw [hk, Node.fst_child]

/- The value of the child to which HOO moves is the larger value of the two children. -/
theorem max_le_nextChild (τ : Node 2 → Fin 2) (B : Node 2 → EReal) (a : Node 2) :
    max (B (a.child 0)) (B (a.child 1)) ≤ B (nextChild τ B a) := by
  unfold nextChild
  split_ifs with h1 h2
  · exact max_le le_rfl h1.le
  · exact max_le h2.le le_rfl
  · have he : B (a.child 0) = B (a.child 1) := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    rw [he, max_self]
    obtain ⟨k, hk⟩ : ∃ k, τ a = k := ⟨_, rfl⟩
    fin_cases k <;> simp [hk, he]

/- From `a`, move to the child given by `nextChild` as long as the current node is in `S`. -/
noncomputable def descend (τ : Node 2 → Fin 2) (S : Finset (Node 2)) (B : Node 2 → EReal)
    (a : Node 2) : Node 2 :=
  if a ∈ S then descend τ S B (nextChild τ B a) else a
termination_by depth (S : Set (Node 2)) + 1 - a.1
decreasing_by
  have := le_depth_coe ‹a ∈ S›
  rw [fst_nextChild]
  omega

theorem descend_eq (τ : Node 2 → Fin 2) (S : Finset (Node 2)) (B : Node 2 → EReal) (a : Node 2) :
    descend τ S B a = if a ∈ S then descend τ S B (nextChild τ B a) else a := by
  rw [descend]

theorem descend_of_not_mem (τ : Node 2 → Fin 2) {S : Finset (Node 2)} (B : Node 2 → EReal)
    {a : Node 2} (h : a ∉ S) : descend τ S B a = a := by
  rw [descend_eq]
  simp only [h, ↓reduceIte]

theorem descend_of_mem (τ : Node 2 → Fin 2) {S : Finset (Node 2)} (B : Node 2 → EReal)
    {a : Node 2} (h : a ∈ S) : descend τ S B a = descend τ S B (nextChild τ B a) := by
  rw [descend_eq]
  simp only [h, ↓reduceIte]

theorem descend_not_mem (τ : Node 2 → Fin 2) (S : Finset (Node 2)) (B : Node 2 → EReal)
    (a : Node 2) : descend τ S B a ∉ S := by
  fun_induction descend τ S B a with
  | case1 a ha ih => exact ih
  | case2 a ha => exact ha

theorem descend_eq_child (τ : Node 2 → Fin 2) (S : Finset (Node 2)) (B : Node 2 → EReal)
    (a : Node 2) (ha : a ∈ S) : ∃ p ∈ S, ∃ k : Fin 2, descend τ S B a = p.child k := by
  fun_induction descend τ S B a with
  | case1 a ha' ih =>
    by_cases hc : nextChild τ B a ∈ S
    · exact ih hc
    · obtain ⟨k, hk⟩ := exists_nextChild_eq τ B a
      exact ⟨a, ha', k, by rw [descend_of_not_mem τ B hc, hk]⟩
  | case2 a ha' => exact absurd ha ha'

/- On a node of `S`, the B-value is at most that of the child to which HOO moves. -/
theorem bValue_le_nextChild (τ : Node 2 → Fin 2) (S : Finset (Node 2)) (u : Node 2 → EReal)
    {a : Node 2} (ha : a ∈ S) : bValue S u a ≤ bValue S u (nextChild τ (bValue S u) a) := by
  rw [bValue_of_mem u ha]
  exact (min_le_right _ _).trans (max_le_nextChild τ (bValue S u) a)

/-! ### The path of a descent -/

section Descent

variable (τ : Node 2 → Fin 2) (S : Finset (Node 2)) (B : Node 2 → EReal)

/- The descent from a node ends at a descendant of the node. -/
theorem isDesc_descend (p : Node 2) : IsDesc p (descend τ S B p) := by
  fun_induction descend τ S B p with
  | case1 p hp ih =>
    obtain ⟨k, hk⟩ := exists_nextChild_eq τ B p
    refine isDesc_trans ?_ ih
    rw [hk]
    exact isDesc_child p k
  | case2 p hp => exact isDesc_refl p

variable {τ S B}

/- A proper descendant `q` of `p` above the end of the descent from the next child of `p`
descends from that next child. -/
theorem isDesc_nextChild_of_isDesc {p q : Node 2} (hpq : IsDesc p q) (hne : p ≠ q)
    (hq : IsDesc q (descend τ S B (nextChild τ B p))) : IsDesc (nextChild τ B p) q := by
  obtain ⟨k, hk⟩ := exists_child_isDesc hpq hne
  have e : p.child k = nextChild τ B p :=
    eq_of_isDesc_of_isDesc (isDesc_trans hk hq) (isDesc_descend τ S B _)
      (by rw [fst_nextChild, Node.fst_child])
  rw [← e]
  exact hk

variable (τ S B)

/- Every node of the path of the descent from `p`, other than its end, is in `S`. -/
theorem mem_of_isDesc_descend (p : Node 2) :
    ∀ q, IsDesc p q → IsDesc q (descend τ S B p) → q ≠ descend τ S B p → q ∈ S := by
  fun_induction descend τ S B p with
  | case1 p hp ih =>
    intro q hpq hqb hne
    by_cases hqp : p = q
    · exact hqp ▸ hp
    · exact ih q (isDesc_nextChild_of_isDesc hpq hqp hqb) hqb hne
  | case2 p hp =>
    intro q hpq hqb hne
    exact absurd (isDesc_antisymm hqb hpq) hne

/- The descent from `p` moves, from each node `q ∈ S` of its path, to the next child of `q`. -/
theorem isDesc_nextChild_descend (p : Node 2) :
    ∀ q, IsDesc p q → IsDesc q (descend τ S B p) → q ∈ S →
      IsDesc (nextChild τ B q) (descend τ S B p) := by
  fun_induction descend τ S B p with
  | case1 p hp ih =>
    intro q hpq hqb hq
    by_cases hqp : p = q
    · subst hqp
      exact isDesc_descend τ S B _
    · exact ih q (isDesc_nextChild_of_isDesc hpq hqp hqb) hqb hq
  | case2 p hp =>
    intro q hpq hqb hq
    exact absurd (isDesc_antisymm hpq hqb ▸ hq) hp

/- The B-values do not decrease along the path of the descent that follows them. -/
theorem bValue_le_of_isDesc_descend (u : Node 2 → EReal) (p : Node 2) :
    ∀ q q', IsDesc p q → IsDesc q q' → IsDesc q' (descend τ S (bValue S u) p) →
      bValue S u q ≤ bValue S u q' := by
  fun_induction descend τ S (bValue S u) p with
  | case1 p hp ih =>
    intro q q' hpq hqq' hq'
    by_cases hqp : p = q
    · subst hqp
      by_cases hq'p : p = q'
      · exact hq'p ▸ le_rfl
      · exact (bValue_le_nextChild τ S u hp).trans
          (ih _ q' (isDesc_refl _) (isDesc_nextChild_of_isDesc hqq' hq'p hq') hq')
    · exact ih q q' (isDesc_nextChild_of_isDesc hpq hqp (isDesc_trans hqq' hq')) hqq' hq'
  | case2 p hp =>
    intro q q' hpq hqq' hq'
    have e1 : p = q' := isDesc_antisymm (isDesc_trans hpq hqq') hq'
    subst e1
    exact (isDesc_antisymm hpq hqq') ▸ le_rfl

end Descent

/-! ### The nodes played by HOO -/

/- The set `𝒯_n` of the nodes played in the first `n` rounds, with the root. -/
def tree (ns : Fin n → Node 2) : Finset (Node 2) := insert Node.root (univ.image ns)

/- The node played by HOO in round `t + 1`, from the rewards of the first `t` rounds, with the
tie-breaking rule `τ t` of that round. -/
noncomputable def hooNode (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (t : ℕ) (y : Fin t → ℝ) : Node 2 :=
  descend (τ t) (tree fun s : Fin t ↦ hooNode ν₁ ρ τ s (Fin.take s s.isLt.le y))
    (bValue (tree fun s : Fin t ↦ hooNode ν₁ ρ τ s (Fin.take s s.isLt.le y))
      (uValue ν₁ ρ (fun s : Fin t ↦ hooNode ν₁ ρ τ s (Fin.take s s.isLt.le y)) y)) Node.root
termination_by t
decreasing_by all_goals exact Fin.isLt _

/- The nodes played in the first `n` rounds. -/
noncomputable def nodes (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (y : Fin n → ℝ) : Fin n → Node 2 :=
  fun s ↦ hooNode ν₁ ρ τ s (Fin.take s s.isLt.le y)

/- The B-values of HOO at the end of the first `n` rounds. -/
noncomputable abbrev hooBValue (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (y : Fin n → ℝ) :
    Node 2 → EReal :=
  bValue (tree (nodes ν₁ ρ τ y)) (uValue ν₁ ρ (nodes ν₁ ρ τ y) y)

theorem hooNode_eq (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (t : ℕ) (y : Fin t → ℝ) :
    hooNode ν₁ ρ τ t y = descend (τ t) (tree (nodes ν₁ ρ τ y)) (hooBValue ν₁ ρ τ y) Node.root := by
  rw [hooNode]
  rfl

theorem nodes_take (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) {m : ℕ} (y : Fin n → ℝ) (hm : m ≤ n)
    (s : Fin m) : nodes ν₁ ρ τ (Fin.take m hm y) s = nodes ν₁ ρ τ y (Fin.castLE hm s) := by
  simp only [nodes, Fin.take_take, Fin.val_castLE]

theorem root_mem_tree (ns : Fin n → Node 2) : Node.root ∈ tree ns := mem_insert_self _ _

theorem mem_tree {ns : Fin n → Node 2} {a : Node 2} :
    a ∈ tree ns ↔ a = Node.root ∨ ∃ t, ns t = a := by
  simp [tree]

theorem tree_take_subset (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) {m : ℕ} (y : Fin n → ℝ) (hm : m ≤ n) :
    tree (nodes ν₁ ρ τ (Fin.take m hm y)) ⊆ tree (nodes ν₁ ρ τ y) := by
  intro a ha
  rcases mem_tree.1 ha with rfl | ⟨t, rfl⟩
  · exact root_mem_tree _
  · rw [nodes_take]
    exact mem_tree.2 (Or.inr ⟨_, rfl⟩)

/- The set `𝒯_{n+1}` is `𝒯_n` with the node of round `n + 1`. -/
theorem tree_nodes_succ (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (y : Fin (n + 1) → ℝ) :
    tree (nodes ν₁ ρ τ y) =
      insert (hooNode ν₁ ρ τ n (Fin.init y)) (tree (nodes ν₁ ρ τ (Fin.init y))) := by
  ext a
  simp only [mem_tree, Finset.mem_insert]
  constructor
  · rintro (rfl | ⟨t, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · rcases Fin.eq_castSucc_or_eq_last t with ⟨s, rfl⟩ | rfl
      · refine Or.inr (Or.inr ⟨s, ?_⟩)
        rw [← Fin.take_eq_init, nodes_take]
        rfl
      · exact Or.inl (by rw [← Fin.take_eq_init]; rfl)
  · rintro (rfl | rfl | ⟨s, rfl⟩)
    · exact Or.inr ⟨Fin.last n, by rw [← Fin.take_eq_init]; rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨s.castSucc, ?_⟩
      rw [← Fin.take_eq_init, nodes_take]
      rfl

theorem hooNode_not_mem_tree (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (t : ℕ) (y : Fin t → ℝ) :
    hooNode ν₁ ρ τ t y ∉ tree (nodes ν₁ ρ τ y) := by
  rw [hooNode_eq]
  exact descend_not_mem _ _ _ _

theorem hooNode_ne_root (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (t : ℕ) (y : Fin t → ℝ) :
    hooNode ν₁ ρ τ t y ≠ Node.root :=
  fun h ↦ hooNode_not_mem_tree ν₁ ρ τ t y (h ▸ root_mem_tree _)

theorem hooNode_eq_child (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (t : ℕ) (y : Fin t → ℝ) :
    ∃ p ∈ tree (nodes ν₁ ρ τ y), ∃ k : Fin 2, hooNode ν₁ ρ τ t y = p.child k := by
  rw [hooNode_eq]
  exact descend_eq_child _ _ _ _ (root_mem_tree _)

/- The nodes of the first `n` rounds are pairwise distinct. -/
theorem nodes_injective (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (y : Fin n → ℝ) :
    Function.Injective (nodes ν₁ ρ τ y) := by
  have key : ∀ s t : Fin n, s < t → nodes ν₁ ρ τ y s ≠ nodes ν₁ ρ τ y t := by
    intro s t hst hEq
    have hmem : nodes ν₁ ρ τ y s ∈ tree (nodes ν₁ ρ τ (Fin.take t t.isLt.le y)) := by
      have := nodes_take ν₁ ρ τ y t.isLt.le ⟨s, hst⟩
      exact mem_tree.2 (Or.inr ⟨⟨s, hst⟩, by rw [this]; rfl⟩)
    have ht : nodes ν₁ ρ τ y t = hooNode ν₁ ρ τ t (Fin.take t t.isLt.le y) := rfl
    exact hooNode_not_mem_tree ν₁ ρ τ t (Fin.take t t.isLt.le y) (ht ▸ hEq ▸ hmem)
  intro s t h
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact absurd h (key s t hst)
  · rfl
  · exact absurd h.symm (key t s hts)

/-- **Each node is played at most once by HOO.** Let `ν₁` and `ρ` be real numbers and fix a
tie-breaking rule for each round. Whatever the real rewards `Y_1, Y_2, …`, the nodes `(H_n, I_n)`,
`n ≥ 1`, that HOO (`hoo`) plays with these parameters, these rules and these rewards are pairwise
distinct.

The nodes that HOO plays depend only on `ν₁`, `ρ`, the tie-breaking rules and the rewards of the
earlier rounds, not on the tree of coverings, the points or the point kernels. So the statement
holds in particular for HOO on a tree of coverings (`TreeOfCoverings`) whose regions are all
nonempty, with `ν₁ > 0`, `0 < ρ < 1`, any point kernels and rewards in `[0, 1]`, the source's
setting, and, as it holds for all tie-breaking rules, for every outcome of the coins with which the
source breaks ties. In Lean, for every sequence of rewards `y : ℕ → ℝ`, the node
`hooNode ν₁ ρ τ t` played in round `t + 1` after the rewards `y 0, …, y (t - 1)` of the first `t`
rounds is injective in `t`, where `τ t : Node 2 → Fin 2` is the tie-breaking rule of round
`t + 1`. Rounds are counted from `0`. -/
theorem hooNode_injective (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (y : ℕ → ℝ) :
    Function.Injective fun t : ℕ ↦ hooNode ν₁ ρ τ t fun s : Fin t ↦ y s := by
  intro s t hst
  let N := max s t + 1
  have hs : s < N := Nat.lt_succ_of_le (le_max_left s t)
  have ht : t < N := Nat.lt_succ_of_le (le_max_right s t)
  have e : ∀ (r : ℕ) (hr : r < N), (hooNode ν₁ ρ τ r fun i : Fin r ↦ y i) =
      nodes ν₁ ρ τ (fun i : Fin N ↦ y i) ⟨r, hr⟩ := fun _ _ ↦ rfl
  have := nodes_injective ν₁ ρ τ (fun i : Fin N ↦ y i)
    ((e s hs).symm.trans (hst.trans (e t ht)))
  simpa using congrArg Fin.val this

/-- **The tree of HOO contains the parent of each of its nodes.** Let `ν₁` and `ρ` be real numbers
and fix a tie-breaking rule for each round. Whatever the real rewards, for every `n ≥ 0`, every node
of `𝒯_n = {(0, 1)} ∪ {(H_t, I_t) : 1 ≤ t ≤ n}`, where `(H_t, I_t)` is the node that HOO (`hoo`)
plays in round `t` with these parameters, these rules and these rewards, other than the root
`(0, 1)` has its parent in `𝒯_n`.

The nodes that HOO plays depend only on `ν₁`, `ρ`, the tie-breaking rules and the rewards of the
earlier rounds, not on the tree of coverings, the points or the point kernels. So the statement
holds in particular for HOO on a tree of coverings (`TreeOfCoverings`) whose regions are all
nonempty, with `ν₁ > 0`, `0 < ρ < 1`, any point kernels and rewards in `[0, 1]`, the source's
setting, and, as it holds for all tie-breaking rules, for every outcome of the coins with which the
source breaks ties. In Lean, with the rewards `y : Fin n → ℝ` of the first `n` rounds and the
tie-breaking rules `τ : ℕ → Node 2 → Fin 2`, `𝒯_n` is `tree (nodes ν₁ ρ τ y)`, and the parent of a
node `b` is the node `a` of which `b` is a child, `b = a.child k`. Rounds and indices are counted
from `0`: the root `(0, 1)` is `Node.root`. -/
theorem exists_parent_mem_tree (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (y : Fin n → ℝ) {b : Node 2}
    (hb : b ∈ tree (nodes ν₁ ρ τ y)) (hroot : b ≠ Node.root) :
    ∃ a ∈ tree (nodes ν₁ ρ τ y), ∃ k : Fin 2, b = a.child k := by
  rcases mem_tree.1 hb with rfl | ⟨t, rfl⟩
  · exact absurd rfl hroot
  · obtain ⟨p, hp, k, hk⟩ := hooNode_eq_child ν₁ ρ τ t (Fin.take t t.isLt.le y)
    exact ⟨p, tree_take_subset ν₁ ρ τ y _ hp, k, hk⟩

/-- **The B-values do not decrease along the path of HOO.** Let `ν₁` and `ρ` be real numbers and fix
a tie-breaking rule for each round. In every round `n ≥ 1` of HOO (`hoo`), whatever the real rewards
of the earlier rounds, let `(g, j)` be a node of `𝒯_{n-1}` and let `(g + 1, j')` be the child to
which HOO moves from `(g, j)`: the child of larger B-value `B_·(n - 1)`, the tie-breaking rule of
round `n` choosing between two children of equal B-value. Then their B-values (`bValue`) satisfy
`B_{g,j}(n - 1) ≤ B_{g+1,j'}(n - 1)`. In particular, the B-values do not decrease along the path
that HOO follows from the root in round `n`.

The nodes and the B-values depend only on `ν₁`, `ρ`, the tie-breaking rules and the rewards of the
earlier rounds, not on the tree of coverings, the points or the point kernels, so the statement
holds in particular for HOO on a tree of coverings (`TreeOfCoverings`) whose regions are all
nonempty, with `ν₁ > 0`, `0 < ρ < 1`, any point kernels and rewards in `[0, 1]`, the source's
setting, and, as it holds for all tie-breaking rules, for every outcome of the coins with which the
source breaks ties. In Lean, round `n = t + 1` reads the rewards `y : Fin t → ℝ` of the first `t`
rounds; `𝒯_t` is `tree (nodes ν₁ ρ τ y)`, the B-values are `hooBValue ν₁ ρ τ y`, and the child to
which HOO moves from `a` is `nextChild (τ t) (hooBValue ν₁ ρ τ y) a`, where
`τ t : Node 2 → Fin 2` is the tie-breaking rule of round `t + 1`. Rounds are counted from `0`. -/
theorem hooBValue_le_nextChild (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (y : Fin n → ℝ) {a : Node 2}
    (ha : a ∈ tree (nodes ν₁ ρ τ y)) :
    hooBValue ν₁ ρ τ y a ≤ hooBValue ν₁ ρ τ y (nextChild (τ n) (hooBValue ν₁ ρ τ y) a) :=
  bValue_le_nextChild (τ n) _ _ ha

/- The node played in round `r + 1` has depth at most `r + 1`. -/
theorem fst_hooNode_le (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (r : ℕ) (y : Fin r → ℝ) :
    (hooNode ν₁ ρ τ r y).1 ≤ r + 1 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    obtain ⟨p, hp, k, hk⟩ := hooNode_eq_child ν₁ ρ τ r y
    rw [hk, Node.fst_child]
    rcases mem_tree.1 hp with rfl | ⟨s, rfl⟩
    · simp [Node.root]
    · have := ih s s.isLt (Fin.take s s.isLt.le y)
      change (hooNode ν₁ ρ τ s (Fin.take s s.isLt.le y)).1 + 1 ≤ r + 1
      omega

/- The set of the nodes played, with the root, contains the ancestors of its nodes. -/
theorem mem_tree_of_isDesc (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (y : Fin n → ℝ) {d : Node 2}
    (hd : d ∈ tree (nodes ν₁ ρ τ y)) {a : Node 2} (had : IsDesc a d) :
    a ∈ tree (nodes ν₁ ρ τ y) := by
  induction hm : d.1 using Nat.strong_induction_on generalizing d with
  | _ m ih =>
    by_cases had' : a = d
    · exact had' ▸ hd
    have hlt : a.1 < d.1 := lt_of_le_of_ne (depth_le_of_isDesc had)
      (fun e ↦ had' (eq_of_isDesc_of_isDesc had (isDesc_refl d) e))
    have hroot : d ≠ Node.root := by
      rintro rfl
      simp [Node.root] at hlt
    obtain ⟨p, hp, k, rfl⟩ := exists_parent_mem_tree ν₁ ρ τ y hd hroot
    have hap : IsDesc a p := isDesc_of_isDesc_of_isDesc had (isDesc_child p k)
      (by rw [Node.fst_child] at hlt; omega)
    exact ih p.1 (by rw [← hm, Node.fst_child]; omega) hp hap rfl

/- A node with a play below it is in the set of the nodes played, with the root. -/
theorem mem_tree_of_count_ne_zero (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (y : Fin n → ℝ) {a : Node 2}
    (h : count (nodes ν₁ ρ τ y) a ≠ 0) : a ∈ tree (nodes ν₁ ρ τ y) := by
  obtain ⟨r, hr⟩ : ∃ r, IsDesc a (nodes ν₁ ρ τ y r) := by
    by_contra hc
    push Not at hc
    exact h (by simp [count, hc])
  exact mem_tree_of_isDesc ν₁ ρ τ y (mem_tree.2 (Or.inr ⟨r, rfl⟩)) hr

/-! ### Measurability -/

instance {K : ℕ} : DiscreteMeasurableSpace (Node K) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_iInf.2 fun _ ↦ MeasurableSpace.measurableSet_top⟩

theorem measurable_bValue {β : Type*} [MeasurableSpace β] (S : Finset (Node 2))
    {u : β → Node 2 → EReal} (hu : ∀ a, Measurable fun y ↦ u y a) (a : Node 2) :
    Measurable fun y ↦ bValue S (u y) a := by
  suffices h : ∀ d (a : Node 2), depth (S : Set (Node 2)) + 1 - a.1 ≤ d →
      Measurable fun y ↦ bValue S (u y) a from h _ a le_rfl
  intro d
  induction d with
  | zero =>
    intro a ha
    have has : a ∉ S := fun h ↦ by have := le_depth_coe h; omega
    simp only [bValue_eq S _ a, has, ↓reduceIte]
    exact measurable_const
  | succ d ih =>
    intro a ha
    by_cases has : a ∈ S
    · have hd := le_depth_coe has
      simp only [bValue_eq S _ a, has, ↓reduceIte]
      exact (hu a).min ((ih _ (by simp only [Node.fst_child]; omega)).max
        (ih _ (by simp only [Node.fst_child]; omega)))
    · simp only [bValue_eq S _ a, has, ↓reduceIte]
      exact measurable_const

theorem measurable_descend {β : Type*} [MeasurableSpace β] (τ : Node 2 → Fin 2)
    (S : Finset (Node 2)) {B : β → Node 2 → EReal} (hB : ∀ a, Measurable fun y ↦ B y a)
    (a : Node 2) : Measurable fun y ↦ descend τ S (B y) a := by
  suffices h : ∀ d (a : Node 2), depth (S : Set (Node 2)) + 1 - a.1 ≤ d →
      Measurable fun y ↦ descend τ S (B y) a from h _ a le_rfl
  intro d
  induction d with
  | zero =>
    intro a ha
    have has : a ∉ S := fun h ↦ by have := le_depth_coe h; omega
    simp only [descend_eq τ S _ a, has, ↓reduceIte]
    exact measurable_const
  | succ d ih =>
    intro a ha
    by_cases has : a ∈ S
    · have hd := le_depth_coe has
      have hc : ∀ k : Fin 2, Measurable fun y ↦ descend τ S (B y) (a.child k) :=
        fun k ↦ ih _ (by simp only [Node.fst_child]; omega)
      have e : (fun y ↦ descend τ S (B y) a) = fun y ↦
          if B y (a.child 1) < B y (a.child 0) then descend τ S (B y) (a.child 0)
          else if B y (a.child 0) < B y (a.child 1) then descend τ S (B y) (a.child 1)
          else descend τ S (B y) (a.child (τ a)) := by
        funext y
        rw [descend_of_mem τ _ has, nextChild]
        split_ifs <;> rfl
      rw [e]
      exact Measurable.ite (measurableSet_lt (hB _) (hB _)) (hc 0)
        (Measurable.ite (measurableSet_lt (hB _) (hB _)) (hc 1) (hc _))
    · simp only [descend_eq τ S _ a, has, ↓reduceIte]
      exact measurable_const

theorem measurable_uValue (ν₁ ρ : ℝ) (ns : Fin n → Node 2) (a : Node 2) :
    Measurable fun ys : Fin n → ℝ ↦ uValue ν₁ ρ ns ys a := by
  unfold uValue
  by_cases h : count ns a = 0
  · simp only [h, ↓reduceIte]
    exact measurable_const
  · simp only [h, ↓reduceIte]
    refine measurable_coe_real_ereal.comp ?_
    unfold mean
    exact (((Finset.measurable_sum _ fun t _ ↦ measurable_pi_apply t).div_const _).add_const
      _).add_const _

theorem measurable_hooNode (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (t : ℕ) :
    Measurable (hooNode ν₁ ρ τ t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hnodes : Measurable fun y : Fin t → ℝ ↦ nodes ν₁ ρ τ y :=
      measurable_pi_iff.2 fun s : Fin t ↦ (ih s s.isLt).comp
        (measurable_pi_iff.2 fun r ↦ measurable_pi_apply _)
    have hF : Measurable fun p : (Fin t → Node 2) × (Fin t → ℝ) ↦
        descend (τ t) (tree p.1) (bValue (tree p.1) (uValue ν₁ ρ p.1 p.2)) Node.root :=
      measurable_from_prod_countable_right fun ns ↦ measurable_descend (τ t) (tree ns)
        (B := fun y ↦ bValue (tree ns) (uValue ν₁ ρ ns y)) (fun a ↦ measurable_bValue (tree ns)
          (u := fun y ↦ uValue ν₁ ρ ns y) (fun b ↦ measurable_uValue ν₁ ρ ns b) a) Node.root
    have e : hooNode ν₁ ρ τ t = (fun p : (Fin t → Node 2) × (Fin t → ℝ) ↦
        descend (τ t) (tree p.1) (bValue (tree p.1) (uValue ν₁ ρ p.1 p.2)) Node.root) ∘
          fun y ↦ (nodes ν₁ ρ τ y, y) :=
      funext fun y ↦ hooNode_eq ν₁ ρ τ t y
    rw [e]
    exact hF.comp (hnodes.prodMk measurable_id)

/-! ### HOO -/

variable {X : Type*} [MeasurableSpace X]

/- Point kernels for HOO: for each round `t + 1`, a Markov kernel that maps a history of the
first `t` rounds and a node to a probability measure on `X` giving mass `1` to the region of the
node. -/
structure PointKernels (T : TreeOfCoverings X) where
  /-- The kernel of round `t + 1`, from the histories of the first `t` rounds and the nodes. -/
  kernel (t : ℕ) : Kernel (History X t × Node 2) X
  /-- Each kernel maps every history and node to a probability measure. -/
  isMarkovKernel_kernel (t : ℕ) : IsMarkovKernel (kernel t)
  /-- The measure of a history and a node gives mass `1` to the region of the node. -/
  kernel_region (t : ℕ) (η : History X t) (a : Node 2) : kernel t (η, a) (T.region a.1 a.2) = 1

attribute [instance] PointKernels.isMarkovKernel_kernel

/- The rewards of a history. -/
def rewards {t : ℕ} (η : History X t) : Fin t → ℝ := fun s ↦ ((η s).2 : ℝ)

theorem measurable_rewards (t : ℕ) : Measurable (rewards (X := X) (t := t)) :=
  measurable_pi_iff.2 fun s ↦
    measurable_subtype_coe.comp (measurable_snd.comp (measurable_pi_apply s))

/-- **Hierarchical optimistic optimization (HOO).** Let `(P_{h,i})` be a tree of coverings
(`TreeOfCoverings`) of a measurable space `𝒳`, and let `ν₁` and `ρ` be real numbers. HOO is also
given, for each round `n ≥ 1`, a tie-breaking rule, which chooses one of the two children of each
node, and a point kernel `κ_n`, a probability kernel that maps a history (`History`) of length
`n - 1` and a node `(h, i)`, the nodes carrying the σ-algebra of all their subsets, to a probability
measure on `𝒳` with `κ_n(·, (h, i))(P_{h,i}) = 1` (for example the point mass at a point chosen in
advance in each region).

HOO plays one node per round. After the rounds `1, …, n`, with played nodes `(H_t, I_t)` and rewards
`Y_t`, it keeps the finite set `𝒯_n = {(0, 1)} ∪ {(H_t, I_t) : 1 ≤ t ≤ n}`, with `𝒯_0 = {(0, 1)}`,
the U-values `U_{h,i}(n)` (`uValue`) given by `ν₁`, `ρ` and the played nodes and rewards, and the
B-values `B_{h,i}(n)` (`bValue`) for `𝒯_n` and these U-values. In round `n ≥ 1`, HOO starts at the
root `(0, 1)` and, as long as the current node belongs to `𝒯_{n-1}`, moves to its child of larger
B-value `B_·(n - 1)`, the tie-breaking rule of round `n` choosing between two children of equal
B-value. As
`𝒯_{n-1}` is finite and each move increases the depth by one, it reaches a node outside `𝒯_{n-1}`:
the node `(H_n, I_n)` played in round `n`. HOO then draws the point `X_n` from `κ_n(η, (H_n, I_n))`,
where `η = (X_1, Y_1, …, X_{n-1}, Y_{n-1})` is the history of the earlier points and of their
rewards in `[0, 1]`.

When HOO interacts with noisy evaluations (`NoisyEvaluations`) of a function, the reward `Y_n` is
that of an evaluation at `X_n`. Point kernels exist only when every region is nonempty. The node
`(H_n, I_n)` depends only on `ν₁`, `ρ`, the tie-breaking rules and the rewards `Y_1, …, Y_{n-1}`,
not on the points `X_1, …, X_{n-1}`. The source takes `ν₁ > 0` and `0 < ρ < 1`, lets the choice of
`X_n` in the region be arbitrary, and breaks ties with a fair coin at each tie (Algorithm 1,
line 10). Its run is the run with the tie-breaking rules given by fair coins drawn in advance, one
for each round and node (`coinRun`, in `HOORandomTies`); a run with given tie-breaking rules has,
in general, another law (in round 1, it plays each child of the root surely or never).

In Lean, `hoo T ν₁ ρ τ κ t η` is the law `κ_{t+1}(η, (H_{t+1}, I_{t+1}))` of the point of round
`t + 1` after the history `η` of the first `t` rounds. The tie-breaking rules are
`τ : ℕ → Node 2 → Fin 2`, the child chosen at a node `a` in round `t + 1` being `a.child (τ t a)`,
and the point kernels
are `κ : PointKernels T`, whose kernel `κ.kernel t : Kernel (History X t × Node 2) X` is `κ_{t+1}`;
every set of nodes is measurable (`DiscreteMeasurableSpace (Node 2)`). The node played,
`hooNode ν₁ ρ τ t (rewards η)`, depends only on the rewards of `η`: it is `descend` from the root
for the set `tree (nodes ν₁ ρ τ y)` and the B-values `hooBValue ν₁ ρ τ y` of the rewards `y`
(`hooNode_eq`). Rounds and indices are counted from `0`: the source's node `(h, i)` is the node
`(h, i - 1)` of `Node 2`, its root `(0, 1)` is `Node.root`, and its children `(h + 1, 2i - 1)` and
`(h + 1, 2i)` are `Node.child _ 0` and `Node.child _ 1`. -/
noncomputable def hoo (T : TreeOfCoverings X) (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2)
    (κ : PointKernels T) (t : ℕ) (η : History X t) : Measure X :=
  κ.kernel t (η, hooNode ν₁ ρ τ t (rewards η))

/- HOO as a strategy of the model of noisy evaluations. -/
noncomputable def hooStrategy (T : TreeOfCoverings X) (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2)
    (κ : PointKernels T) : Strategy X where
  kernel t := (κ.kernel t).comap (fun η ↦ (η, hooNode ν₁ ρ τ t (rewards η)))
    (measurable_id.prodMk ((measurable_hooNode ν₁ ρ τ t).comp (measurable_rewards t)))
  isMarkovKernel_kernel _ := inferInstance

theorem hooStrategy_kernel_apply (T : TreeOfCoverings X) (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2)
    (κ : PointKernels T) (t : ℕ) (η : History X t) :
    (hooStrategy T ν₁ ρ τ κ).kernel t η = hoo T ν₁ ρ τ κ t η := rfl

/-- **HOO is a strategy.** Let `(P_{h,i})` be a tree of coverings (`TreeOfCoverings`) of a
measurable space `𝒳`, let `ν₁` and `ρ` be real numbers, and fix a tie-breaking rule for each round
and point kernels `κ_n` for HOO (`hoo`). For `n ≥ 1` and a history (`History`) `η` of length
`n - 1`, let `(H_n, I_n)(η)` be the node HOO plays in round `n` after `η`, and
`π_n(η) = κ_n(η, (H_n, I_n)(η))`.
Then `(π_n)_{n ≥ 1}` is a strategy (`Strategy`).

The source's setting, with regions that are all nonempty, `ν₁ > 0` and `0 < ρ < 1`, is a special
case, for tie-breaking rules given in advance; point kernels exist only when every region is
nonempty. In Lean, there is a strategy `π` whose
kernel `π.kernel t` maps every history `η` of the first `t` rounds to
`hoo T ν₁ ρ τ κ t η = π_{t+1}(η)`: each `π_{t+1}(η)` is a probability measure, and `η ↦ π_{t+1}(η)`
is measurable, as the node played is a measurable function of the rewards of `η`
(`measurable_hooNode`). Rounds are counted from `0`. -/
theorem exists_strategy_kernel_eq_hoo (T : TreeOfCoverings X) (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2)
    (κ : PointKernels T) :
    ∃ π : Strategy X, ∀ t (η : History X t), π.kernel t η = hoo T ν₁ ρ τ κ t η :=
  ⟨hooStrategy T ν₁ ρ τ κ, hooStrategy_kernel_apply T ν₁ ρ τ κ⟩

theorem hoo_region (T : TreeOfCoverings X) (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (κ : PointKernels T)
    (t : ℕ) (η : History X t) :
    hoo T ν₁ ρ τ κ t η
      (T.region (hooNode ν₁ ρ τ t (rewards η)).1 (hooNode ν₁ ρ τ t (rewards η)).2) = 1 :=
  κ.kernel_region _ _ _

/- The point kernels that play a point chosen in advance in each region. -/
noncomputable def PointKernels.ofPoints {T : TreeOfCoverings X} (x : Node 2 → X)
    (hx : ∀ a, x a ∈ T.region a.1 a.2) : PointKernels T where
  kernel t := Kernel.deterministic (fun p : History X t × Node 2 ↦ x p.2)
    ((Measurable.of_discrete (f := x)).comp measurable_snd)
  isMarkovKernel_kernel _ := inferInstance
  kernel_region _ η a := by
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (T.measurableSet_region _ _)]
    simp [hx a]

theorem hooStrategy_ofPoints_isDeterministic (T : TreeOfCoverings X) (ν₁ ρ : ℝ)
    (τ : ℕ → Node 2 → Fin 2) (x : Node 2 → X) (hx : ∀ a, x a ∈ T.region a.1 a.2) :
    (hooStrategy T ν₁ ρ τ (PointKernels.ofPoints x hx)).IsDeterministic :=
  Strategy.isDeterministic_of_kernel_eq _ (fun t η ↦ x (hooNode ν₁ ρ τ t (rewards η)))
    (fun t ↦ (Measurable.of_discrete (f := x)).comp
      ((measurable_hooNode ν₁ ρ τ t).comp (measurable_rewards t)))
    fun _ ↦ Kernel.ext fun _ ↦ rfl

end HOO

end Cslib.MachineLearning.OptimisticOptimization
