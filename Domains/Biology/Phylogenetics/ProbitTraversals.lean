/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Tree.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two traversals in the phylogenetic probit model

For the recurrences of Zhang et al. used in `phylogeneticProbit_conditionalPrecision_gradient`,
verify the tip order, positivity of the incoming variances and the exact arithmetic
counts. These are statements about the specified algorithm, not a proof of its
Gaussian interpretation. Forming the supplied trait precision is not charged.
-/

@[expose] public section

namespace WantedExt.Biology.PhylogeneticProbitGradientWanted

open Matrix

/-- A tip label, or an internal node with the lengths to its left and right children.
Biological tips are nodes with two empty children. -/
abbrev NodeData (N : ℕ) := Option (Fin N) × (ℝ × ℝ)

/-- Tip indices in left-to-right order, stopping at labelled nodes. -/
def tipLabels {N : ℕ} : BinaryTree (NodeData N) → List (Fin N)
  | .nil => []
  | .node (some i, _) _ _ => [i]
  | .node (none, _) l r => tipLabels l ++ tipLabels r

/-- A labelled leaf or a fork with two admissible subtrees and positive branch lengths. -/
def Admissible {N : ℕ} : BinaryTree (NodeData N) → Prop
  | .nil => False
  | .node (some _, _) l r => l = .nil ∧ r = .nil
  | .node (none, (t, s)) l r => Admissible l ∧ Admissible r ∧ 0 < t ∧ 0 < s

/-- Every taxon labels exactly one tip, and every branch has positive length. -/
def WellFormed {N : ℕ} (G : BinaryTree (NodeData N)) : Prop :=
  Admissible G ∧ (tipLabels G).Perm (List.finRange N)

/-- The mean and scalar variance multiplying the common trait covariance. -/
structure Message (P : ℕ) where
  variance : ℝ
  mean : Fin P → ℝ

/-- Real arithmetic operations and biological node visits, alongside the result.
Each scalar addition, subtraction, multiplication, division or reciprocal costs one.
Assignments, indexing and list bookkeeping are excluded from this arithmetic model. -/
structure Pass (α : Type*) where
  value : α
  operations : ℕ
  visits : ℕ

/-- Read the cached message at a subtree root, defaulting to zero on the empty tree. -/
def rootMessage {N P : ℕ} : BinaryTree (NodeData N × Message P) → Message P
  | .nil => ⟨0, 0⟩
  | .node a _ _ => a.2

/-- The post-order combination of the messages `l`, `r` of two children on branches of lengths `t`,
`s`: variance v = ((l.variance + t)⁻¹ + (r.variance + s)⁻¹)⁻¹, mean v · ((l.variance + t)⁻¹ l.mean +
(r.variance + s)⁻¹ r.mean).

Source: [Z. Zhang et al., *Large-scale inference of correlation among mixed-type biological
traits with phylogenetic multivariate probit models* (§3.1.3, Eq. (3.18))][zhang2019probit]. -/
noncomputable def combine {P : ℕ} (t s : ℝ) (l r : Message P) : Message P :=
  let a := (l.variance + t)⁻¹
  let b := (r.variance + s)⁻¹
  let v := (a + b)⁻¹
  ⟨v, fun j => v * (a * l.mean j + b * r.mean j)⟩

/-- Stores at tip i the message with variance 0 and mean X i, and at an unlabelled node with branch
lengths (t, s) the message `combine t s` of its children's messages; it counts 6 + 4P operations and
one visit per unlabelled node, and one visit per tip. -/
noncomputable def postorder {N P : ℕ} (X : Fin N → Fin P → ℝ) :
    BinaryTree (NodeData N) → Pass (BinaryTree (NodeData N × Message P))
  | .nil => ⟨.nil, 0, 0⟩
  | .node (some i, ts) _ _ =>
      ⟨.node ((some i, ts), ⟨0, X i⟩) .nil .nil, 0, 1⟩
  | .node (none, (t, s)) l r =>
      let L := postorder X l
      let R := postorder X r
      let m := combine t s (rootMessage L.value) (rootMessage R.value)
      ⟨.node ((none, (t, s)), m) L.value R.value,
        L.operations + R.operations + 6 + 4 * P, L.visits + R.visits + 1⟩

/-- Combine the parent outside message with the sibling message,
then add the branch variance to the child.

Source: [Z. Zhang et al., *Large-scale inference of correlation among mixed-type biological
traits with phylogenetic multivariate probit models* (§3.1.3, Eq. (3.20))][zhang2019probit]. -/
noncomputable def descend {P : ℕ} (outside sibling : Message P) (s t : ℝ) : Message P :=
  let a := (sibling.variance + s)⁻¹
  let b := outside.variance⁻¹
  let v := (a + b)⁻¹
  ⟨v + t, fun j => v * (a * sibling.mean j + b * outside.mean j)⟩

/-- From the message `outside` at the root, an unlabelled node with branch lengths (t, s) passes
`descend outside m_r s t` to its left child and `descend outside m_l t s` to its right child (m_l,
m_r its children's post-order messages); it lists each tip with the message reaching it and counts
2(6 + 4P) operations and one visit per unlabelled node, one visit per tip. -/
noncomputable def preorder {N P : ℕ} : BinaryTree (NodeData N × Message P) →
    Message P → Pass (List (Fin N × Message P))
  | .nil, _ => ⟨[], 0, 0⟩
  | .node ((some i, _), _) _ _, outside => ⟨[(i, outside)], 0, 1⟩
  | .node ((none, (t, s)), _) l r, outside =>
      let L := preorder l (descend outside (rootMessage r) s t)
      let R := preorder r (descend outside (rootMessage l) t s)
      ⟨L.value ++ R.value, L.operations + R.operations + 2 * (6 + 4 * P),
        L.visits + R.visits + 1⟩

/-- Run both passes, counting one extra reciprocal for the initial variance. -/
noncomputable def twoPass {N P : ℕ} (G : BinaryTree (NodeData N))
    (X : Fin N → Fin P → ℝ) (μ₀ : Fin P → ℝ) (κ : ℝ) :
    Pass (List (Fin N × Message P)) :=
  let B := postorder X G
  let A := preorder B.value ⟨κ⁻¹, μ₀⟩
  ⟨A.value, 1 + B.operations + A.operations, B.visits + A.visits⟩

/-- The quantities computed for a single tip in the probit traversal. -/
structure TipResult (N P : ℕ) where
  /-- Taxon index. -/
  tip : Fin N
  /-- Incoming mean. -/
  mean : Fin P → ℝ
  /-- Trait precision scaled by the inverse incoming variance. -/
  precision : Matrix (Fin P) (Fin P) ℝ
  /-- Precision applied to the residual. -/
  action : Fin P → ℝ

/-- For each tip i of the two-pass list, returns its mean μ_i, Q_i = w_i⁻¹ • H and Q_i (X i − μ_i),
where (μ_i, w_i) is the message reaching i; adds 1 + P² + P + P(2P − 1) operations per tip; H is not
counted. -/
noncomputable def evaluate {N P : ℕ} (G : BinaryTree (NodeData N))
    (X : Fin N → Fin P → ℝ) (μ₀ : Fin P → ℝ) (κ : ℝ)
    (H : Matrix (Fin P) (Fin P) ℝ) : Pass (List (TipResult N P)) :=
  let A := twoPass G X μ₀ κ
  ⟨A.value.map (fun a =>
      let Pi := a.2.variance⁻¹ • H
      ⟨a.1, a.2.mean, Pi, Pi *ᵥ (X a.1 - a.2.mean)⟩),
    A.operations + A.value.length * (1 + P ^ 2 + P + P * (P + (P - 1))), A.visits⟩

variable {N P : ℕ} {G : BinaryTree (NodeData N)}

-- Carry the number of forks additively: one less than the number of leaves.
-- The outside message may change at every recursive call.
private theorem counts (X : Fin N → Fin P → ℝ) (hG : Admissible G) (m : Message P) :
    let k := (tipLabels G).length
    let B := postorder X G
    let A := preorder B.value m
    B.visits + 1 = 2 * k ∧ A.visits + 1 = 2 * k ∧
    B.operations + (6 + 4 * P) = k * (6 + 4 * P) ∧
    A.operations + 2 * (6 + 4 * P) = k * (2 * (6 + 4 * P)) ∧
    A.value.map Prod.fst = tipLabels G := by
  induction G generalizing m with
  | nil => simp [Admissible] at hG
  | node a l r il ir =>
    rcases a with ⟨_ | i, t, s⟩
    · obtain ⟨hl, hr, _, _⟩ := hG
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := il hl (descend m (rootMessage (postorder X r).value) s t)
      obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := ir hr (descend m (rootMessage (postorder X l).value) t s)
      simp only [tipLabels, postorder, preorder, List.map_append, List.length_append, add_mul]
      exact ⟨by omega, by omega, by omega, by omega, by rw [h₅, g₅]⟩
    · simp [tipLabels, postorder, preorder]

/-- On a well-formed tree the two traversals each visit `2N - 1` nodes. The returned
messages are in tip order and the exact cost is one reciprocal plus three combinations
of cost `6 + 4P` at every fork, independently of the data and initial message. -/
theorem probit_traversals (hG : WellFormed G) (X : Fin N → Fin P → ℝ)
    (μ₀ : Fin P → ℝ) (κ : ℝ) :
    (postorder X G).visits = 2 * N - 1 ∧
    (preorder (postorder X G).value ⟨κ⁻¹, μ₀⟩).visits = 2 * N - 1 ∧
    (twoPass G X μ₀ κ).operations = 1 + (N - 1) * (3 * (6 + 4 * P)) ∧
    (twoPass G X μ₀ κ).value.map Prod.fst = tipLabels G := by
  have hk : (tipLabels G).length = N := by simpa using hG.2.length_eq
  obtain ⟨ha, hb, hc, hd, he⟩ := counts X hG.1 ⟨κ⁻¹, μ₀⟩
  rw [hk] at ha hb hc hd
  refine ⟨by omega, by omega, ?_, he⟩
  have hn : 0 < N := by omega
  simp only [twoPass]
  rw [Nat.sub_mul, one_mul]
  rw [show 3 * (6 + 4 * P) = 6 + 4 * P + 2 * (6 + 4 * P) by ring, mul_add N]
  omega

/-- With at least one trait, the messages use at most `31NP` operations. Evaluation
with a supplied precision matrix adds exactly `N(1 + 3P²)`, giving at most `40NP²` in
all, with the same tip order and hence one output per taxon. -/
theorem probit_evaluation_cost (hG : WellFormed G) (hP : 0 < P) (X : Fin N → Fin P → ℝ)
    (μ₀ : Fin P → ℝ) (κ : ℝ) (H : Matrix (Fin P) (Fin P) ℝ) :
    (twoPass G X μ₀ κ).operations ≤ 31 * N * P ∧
    (evaluate G X μ₀ κ H).operations = (twoPass G X μ₀ κ).operations + N * (1 + 3 * P ^ 2) ∧
    (evaluate G X μ₀ κ H).operations ≤ 40 * N * P ^ 2 ∧
    ((evaluate G X μ₀ κ H).value.map TipResult.tip).Perm (List.finRange N) := by
  obtain ⟨hv, _, hc, ht⟩ := probit_traversals hG X μ₀ κ
  have hk : (twoPass G X μ₀ κ).value.length = N := by
    simpa using (congrArg List.length ht).trans hG.2.length_eq
  have hn : 0 < N := by
    have h := (counts X hG.1 ⟨κ⁻¹, μ₀⟩).1
    rw [show (tipLabels G).length = N by simpa using hG.2.length_eq] at h
    omega
  have hcost : (twoPass G X μ₀ κ).operations ≤ 31 * N * P := by
    rw [hc]
    have h := Nat.mul_le_mul (Nat.sub_le N 1) (show 3 * (6 + 4 * P) ≤ 30 * P by omega)
    nlinarith [show 0 < N * P by positivity]
  have he : (evaluate G X μ₀ κ H).operations =
      (twoPass G X μ₀ κ).operations + N * (1 + 3 * P ^ 2) := by
    have hp : P * (P - 1) + P = P ^ 2 := by
      rw [sq, ← Nat.mul_succ, show (P - 1).succ = P by omega]
    simp only [evaluate, hk]
    congr 2
    rw [mul_add]
    nlinarith
  refine ⟨hcost, he, ?_, ?_⟩
  · rw [he]
    have hpp : P ≤ P ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left N hpp, Nat.mul_le_mul_left N hP]
  · simp only [evaluate, List.map_map]
    exact (List.Perm.of_eq ht).trans hG.2

private theorem variances (hG : Admissible G) (X : Fin N → Fin P → ℝ) (m : Message P)
    (hm : 0 < m.variance) :
    0 ≤ (rootMessage (postorder X G).value).variance ∧
    ∀ a ∈ (preorder (postorder X G).value m).value, 0 < a.2.variance := by
  induction G generalizing m with
  | nil => simp [Admissible] at hG
  | node a l r il ir =>
    rcases a with ⟨_ | i, t, s⟩
    · obtain ⟨hl, hr, ht, hs⟩ := hG
      have hL := (il hl m hm).1
      have hR := (ir hr m hm).1
      constructor
      · simp only [postorder, rootMessage, combine]
        exact (inv_pos.mpr (add_pos (inv_pos.mpr (add_pos_of_nonneg_of_pos hL ht))
          (inv_pos.mpr (add_pos_of_nonneg_of_pos hR hs)))).le
      · intro b hb
        simp only [postorder, preorder, List.mem_append] at hb
        rcases hb with hb | hb
        · exact (il hl (descend m (rootMessage (postorder X r).value) s t)
            (by simp only [descend]; positivity)).2 b hb
        · exact (ir hr (descend m (rootMessage (postorder X l).value) t s)
            (by simp only [descend]; positivity)).2 b hb
    · simp [postorder, preorder, rootMessage, hm]

/-- A positive root precision and positive branch lengths on an admissible tree
make every incoming tip variance strictly positive, including for a single tip. -/
theorem probit_tip_variance (hG : Admissible G) (X : Fin N → Fin P → ℝ)
    (μ₀ : Fin P → ℝ) {κ : ℝ} (hk : 0 < κ) :
    ∀ a ∈ (twoPass G X μ₀ κ).value, 0 < a.2.variance :=
  (variances hG X ⟨κ⁻¹, μ₀⟩ (inv_pos.mpr hk)).2

end WantedExt.Biology.PhylogeneticProbitGradientWanted
