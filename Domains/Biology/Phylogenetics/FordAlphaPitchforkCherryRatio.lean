/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordAlphaModel
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Ratio of pitchforks to cherries under Ford's alpha model

For `0 ≤ α < 1`, the pitchfork and cherry counts `Aₙ` and `Cₙ` of the Ford tree `Tₙ`
(`Domains.Biology.Phylogenetics.FordAlphaModel`) satisfy `Aₙ / Cₙ → 1 / 2` almost surely.

The proof here does not follow the urn-model argument of the source. Attaching the new leaf to
an edge chosen with the Ford weights changes the counts by bounded amounts, with
conditional mean drifts `(1 - α) (n - 2 Cₙ) / (n - α)` for `Cₙ` and
`((2 - α) Cₙ - (3 - 2 α) Aₙ) / (n - α)` for `Aₙ`. These give second-moment bounds `O(n)` for
`Cₙ - μ n`, with `μ = (1 - α) / (3 - 2 α)`, and for `Aₙ - Cₙ / 2`. Chebyshev's inequality and the
Borel–Cantelli lemma along the squares `n = k²`, together with the bounded increments, then give
`Cₙ / n → μ > 0` and `(Aₙ - Cₙ / 2) / n → 0` almost surely.

## References

* Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, [*Distributions of cherries and pitchforks for the
  Ford model*](https://doi.org/10.1016/j.tpb.2022.12.002), Theoretical Population Biology 149
  (2023), 27–38; numbering as in arXiv:2110.02850.
-/

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)

namespace Domains.Biology.Phylogenetics.FordAlphaPitchforkCherryRatio

open Domains.Biology.Phylogenetics.FordAlphaModel

/-- Preorder serialization of a planar tree. -/
private def ser : PlaneTree ℕ → List (Option ℕ)
  | .leaf a => [some a]
  | .node l r => none :: (ser l ++ ser r)

/-- Parsing a serialized tree, with a bound on the recursion depth. -/
private def deser : ℕ → List (Option ℕ) → Option (PlaneTree ℕ × List (Option ℕ))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, some a :: rest => some (.leaf a, rest)
  | n + 1, none :: rest =>
    match deser n rest with
    | none => none
    | some (l, rest1) =>
      match deser n rest1 with
      | none => none
      | some (r, rest2) => some (.node l r, rest2)

private theorem deser_ser : ∀ (t : PlaneTree ℕ) (n : ℕ) (rest : List (Option ℕ)),
    (ser t).length ≤ n → deser n (ser t ++ rest) = some (t, rest)
  | .leaf _, 0, _, h => by simp only [ser, List.length_singleton] at h; omega
  | .leaf _, _ + 1, _, _ => rfl
  | .node _ _, 0, _, h => by simp only [ser, List.length_cons] at h; omega
  | .node l r, n + 1, rest, h => by
    simp only [ser, List.length_cons, List.length_append] at h
    have hl : (ser l).length ≤ n := by omega
    have hr : (ser r).length ≤ n := by omega
    simp only [ser, List.cons_append, List.append_assoc, deser, deser_ser l n _ hl,
      deser_ser r n _ hr]

private theorem ser_injective : Function.Injective ser := by
  intro a b h
  have ha := deser_ser a (ser a).length [] le_rfl
  have hb := deser_ser b (ser a).length [] (by rw [h])
  rw [show ser a ++ [] = ser b ++ [] by rw [h]] at ha
  rw [ha] at hb
  exact (Prod.mk.inj (Option.some.inj hb)).1

private theorem countable_planeTree : Countable (PlaneTree ℕ) := ser_injective.countable
attribute [local instance] countable_planeTree

/-- Edge positions, with every set measurable. -/
@[instance_reducible] private def edgePosMeasurableSpace : MeasurableSpace EdgePos := ⊤
attribute [local instance] edgePosMeasurableSpace
private theorem edgePos_discrete : DiscreteMeasurableSpace EdgePos := ⟨fun _ => trivial⟩
attribute [local instance] edgePos_discrete

/-- Planar trees, with every set measurable. -/
@[instance_reducible] private def treeMeasurableSpace : MeasurableSpace (PlaneTree ℕ) := ⊤
attribute [local instance] treeMeasurableSpace
private theorem tree_discrete : DiscreteMeasurableSpace (PlaneTree ℕ) := ⟨fun _ => trivial⟩
attribute [local instance] tree_discrete

/-- Number of leaves. -/
private def nl (t : PlaneTree ℕ) : ℕ := Multiset.card t.leaves

@[simp] private theorem nl_leaf (a : ℕ) : nl (.leaf a) = 1 := by simp [nl, PlaneTree.leaves]
@[simp] private theorem nl_node (l r : PlaneTree ℕ) : nl (.node l r) = nl l + nl r := by
  simp [nl, PlaneTree.leaves]

private theorem one_le_nl : ∀ t : PlaneTree ℕ, 1 ≤ nl t
  | .leaf _ => by simp
  | .node l r => by have := one_le_nl l; simp; omega

/-- Is the tree a leaf. -/
private def IsLeaf : PlaneTree ℕ → Prop
  | .leaf _ => True
  | .node _ _ => False

private instance instDecidableIsLeaf : DecidablePred IsLeaf
  | .leaf _ => isTrue trivial
  | .node _ _ => isFalse id

@[simp] private theorem isLeaf_leaf (a : ℕ) : IsLeaf (.leaf a) := trivial
@[simp] private theorem not_isLeaf_node (l r : PlaneTree ℕ) : ¬ IsLeaf (.node l r) := id

@[simp] private theorem cherryCount_leaf (a : ℕ) : cherryCount (.leaf a) = 0 := rfl
@[simp] private theorem pitchforkCount_leaf (a : ℕ) : pitchforkCount (.leaf a) = 0 := rfl

private theorem cherryCount_node (l r : PlaneTree ℕ) :
    cherryCount (.node l r) = if IsLeaf l ∧ IsLeaf r then 1 else cherryCount l + cherryCount r := by
  cases l <;> cases r <;> simp [cherryCount, IsLeaf]

private theorem pitchforkCount_node (l r : PlaneTree ℕ) :
    pitchforkCount (.node l r) =
      (if nl l + nl r = 3 then 1 else 0) + pitchforkCount l + pitchforkCount r := by
  have h : Multiset.card (PlaneTree.node l r).leaves = nl l + nl r := by
    simp [nl, PlaneTree.leaves]
  simp only [pitchforkCount, h]

private theorem cherryCount_le : ∀ t : PlaneTree ℕ, cherryCount t ≤ nl t
  | .leaf _ => by simp [cherryCount]
  | .node l r => by
    rw [cherryCount_node]; have := cherryCount_le l; have := cherryCount_le r
    have := one_le_nl l
    split_ifs <;> simp <;> omega

private theorem pitchforkCount_le : ∀ t : PlaneTree ℕ, pitchforkCount t ≤ nl t
  | .leaf _ => by simp [pitchforkCount]
  | .node l r => by
    rw [pitchforkCount_node]; have := pitchforkCount_le l; have := pitchforkCount_le r
    have := one_le_nl l; have := one_le_nl r
    split_ifs with h
    · -- three leaves: one side has one leaf, contributing no pitchfork
      simp only [nl_node]
      rcases l with _ | ⟨l1, l2⟩ <;> rcases r with _ | ⟨r1, r2⟩
      · simp at h
      · simp [pitchforkCount] at *; omega
      · simp [pitchforkCount] at *; omega
      · have := one_le_nl l1; have := one_le_nl l2; have := one_le_nl r1; have := one_le_nl r2
        simp at h; omega
    · simp; omega

/-- Relative edge paths of a tree: `[]` is the edge above it. -/
private def relEdges : PlaneTree ℕ → List (List Bool)
  | .leaf _ => [[]]
  | .node l r => [] :: ((relEdges l).map (false :: ·) ++ (relEdges r).map (true :: ·))

/-- Attaching a leaf at a relative edge. -/
private def attachRel (t : PlaneTree ℕ) (lab : ℕ) : List Bool → PlaneTree ℕ
  | [] => .node t (.leaf lab)
  | b :: q => attachDown t (b :: q) lab

/-- Pendancy of a relative edge. -/
private def pendRel (t : PlaneTree ℕ) (q : List Bool) : Bool :=
  match childAt t q with
  | some (.leaf _) => true
  | _ => false

private theorem attachRel_node_false (l r : PlaneTree ℕ) (lab : ℕ) (q : List Bool) :
    attachRel (.node l r) lab (false :: q) = .node (attachRel l lab q) r := by
  cases q <;> rfl

private theorem attachRel_node_true (l r : PlaneTree ℕ) (lab : ℕ) (q : List Bool) :
    attachRel (.node l r) lab (true :: q) = .node l (attachRel r lab q) := by
  cases q <;> rfl

private theorem pendRel_node_false (l r : PlaneTree ℕ) (q : List Bool) :
    pendRel (.node l r) (false :: q) = pendRel l q := rfl

private theorem pendRel_node_true (l r : PlaneTree ℕ) (q : List Bool) :
    pendRel (.node l r) (true :: q) = pendRel r q := rfl

/-- Weighted sum over relative edges. -/
private noncomputable def relSum (α : ℝ) (lab : ℕ) (f : PlaneTree ℕ → ℝ) (t : PlaneTree ℕ) : ℝ :=
  ((relEdges t).map (fun q => edgeWeight (pendRel t q) α * f (attachRel t lab q))).sum

private theorem relSum_leaf (α : ℝ) (lab : ℕ) (f : PlaneTree ℕ → ℝ) (a : ℕ) :
    relSum α lab f (.leaf a) = (1 - α) * f (.node (.leaf a) (.leaf lab)) := by
  simp [relSum, relEdges, pendRel, childAt, edgeWeight, attachRel]

private theorem relSum_node (α : ℝ) (lab : ℕ) (f : PlaneTree ℕ → ℝ) (l r : PlaneTree ℕ) :
    relSum α lab f (.node l r) = α * f (.node (.node l r) (.leaf lab)) +
      relSum α lab (fun x => f (.node x r)) l + relSum α lab (fun x => f (.node l x)) r := by
  simp only [relSum, relEdges, List.map_cons, List.map_append, List.map_map, List.sum_cons,
    List.sum_append]
  have h0 : pendRel (.node l r) [] = false := rfl
  have h1 : attachRel (.node l r) lab [] = .node (.node l r) (.leaf lab) := rfl
  rw [h0, h1]
  simp only [edgeWeight, Bool.false_eq_true, ↓reduceIte, add_assoc]
  congr 2
  · congr 1; apply List.map_congr_left; intro q _
    simp only [Function.comp, pendRel_node_false, attachRel_node_false]; rfl
  · congr 1; apply List.map_congr_left; intro q _
    simp only [Function.comp, pendRel_node_true, attachRel_node_true]; rfl

private theorem relSum_add (α : ℝ) (lab : ℕ) (f g : PlaneTree ℕ → ℝ) (t : PlaneTree ℕ) :
    relSum α lab (fun x => f x + g x) t = relSum α lab f t + relSum α lab g t := by
  simp only [relSum, mul_add, List.sum_map_add]

private theorem relSum_mul (α : ℝ) (lab : ℕ) (c : ℝ) (f : PlaneTree ℕ → ℝ) (t : PlaneTree ℕ) :
    relSum α lab (fun x => c * f x) t = c * relSum α lab f t := by
  simp only [relSum, ← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro q _; ring

private theorem relSum_one (α : ℝ) (lab : ℕ) : ∀ t : PlaneTree ℕ,
    relSum α lab (fun _ => 1) t = nl t - α
  | .leaf a => by rw [relSum_leaf]; simp
  | .node l r => by
    rw [relSum_node, relSum_one α lab l, relSum_one α lab r]; push_cast [nl_node]; ring

private theorem relSum_const (α : ℝ) (lab : ℕ) (c : ℝ) (t : PlaneTree ℕ) :
    relSum α lab (fun _ => c) t = c * (nl t - α) := by
  rw [← relSum_one α lab t, ← relSum_mul]; simp

private theorem relSum_le (α : ℝ) (lab : ℕ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (f g : PlaneTree ℕ → ℝ)
    (t : PlaneTree ℕ) (h : ∀ q ∈ relEdges t, f (attachRel t lab q) ≤ g (attachRel t lab q)) :
    relSum α lab f t ≤ relSum α lab g t := by
  unfold relSum
  apply List.sum_le_sum
  intro q hq
  have hw : 0 ≤ edgeWeight (pendRel t q) α := by
    unfold edgeWeight; split_ifs <;> linarith [hα.1, hα.2]
  exact mul_le_mul_of_nonneg_left (h q hq) hw

private theorem attachRel_node_ne_leaf (l r : PlaneTree ℕ) (lab : ℕ) (q : List Bool) :
    ¬ IsLeaf (attachRel (.node l r) lab q) := by
  rcases q with _ | ⟨b, q⟩
  · simp [attachRel, IsLeaf]
  · cases b <;> cases q <;> simp [attachRel, attachDown, IsLeaf]

private theorem nl_attachRel (lab : ℕ) : ∀ (t : PlaneTree ℕ), ∀ q ∈ relEdges t,
    nl (attachRel t lab q) = nl t + 1
  | .leaf a, q, hq => by
    simp only [relEdges, List.mem_singleton] at hq; subst hq; simp [attachRel]
  | .node l r, q, hq => by
    simp only [relEdges, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with rfl | ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · simp [attachRel]
    · rw [attachRel_node_false]; simp [nl_attachRel lab l q' hq']; ring
    · rw [attachRel_node_true]; simp [nl_attachRel lab r q' hq']; ring

private theorem not_isLeaf_attachRel (lab : ℕ) (t : PlaneTree ℕ) (q : List Bool)
    (hq : q ∈ relEdges t) :
    ¬ IsLeaf (attachRel t lab q) := by
  rcases t with a | ⟨l, r⟩
  · simp only [relEdges, List.mem_singleton] at hq; subst hq; simp [attachRel, IsLeaf]
  · exact attachRel_node_ne_leaf l r lab q

private theorem cherry_attachRel (lab : ℕ) : ∀ (t : PlaneTree ℕ), ∀ q ∈ relEdges t,
    cherryCount (attachRel t lab q) = cherryCount t ∨
      cherryCount (attachRel t lab q) = cherryCount t + 1
  | .leaf a, q, hq => by
    simp only [relEdges, List.mem_singleton] at hq; subst hq; right; simp [attachRel, cherryCount]
  | .node l r, q, hq => by
    simp only [relEdges, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with rfl | ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · left; simp only [attachRel]; rw [cherryCount_node]; simp
    · rw [attachRel_node_false, cherryCount_node, cherryCount_node]
      have hnl := not_isLeaf_attachRel lab l q' hq'
      have ih := cherry_attachRel lab l q' hq'
      rcases l with a | ⟨l1, l2⟩
      · simp only [relEdges, List.mem_singleton] at hq'; subst hq'
        rcases r with b | ⟨r1, r2⟩
        · simp [attachRel, cherryCount]
        · simp [attachRel, cherryCount_node, add_comm]
      · simp only [hnl, false_and, ↓reduceIte, not_isLeaf_node]; omega
    · rw [attachRel_node_true, cherryCount_node, cherryCount_node]
      have hnl := not_isLeaf_attachRel lab r q' hq'
      have ih := cherry_attachRel lab r q' hq'
      rcases r with a | ⟨r1, r2⟩
      · simp only [relEdges, List.mem_singleton] at hq'; subst hq'
        rcases l with b | ⟨l1, l2⟩
        · simp [attachRel, cherryCount]
        · simp [attachRel, cherryCount_node]
      · simp only [hnl, and_false, ↓reduceIte, not_isLeaf_node]; omega

private theorem relSum_congr (α : ℝ) (lab : ℕ) (f g : PlaneTree ℕ → ℝ) (t : PlaneTree ℕ)
    (h : ∀ q ∈ relEdges t, f (attachRel t lab q) = g (attachRel t lab q)) :
    relSum α lab f t = relSum α lab g t := by
  unfold relSum
  congr 1
  apply List.map_congr_left
  intro q hq
  rw [h q hq]

private theorem cherryCount_node_real (l r : PlaneTree ℕ) :
    (cherryCount (.node l r) : ℝ) =
      cherryCount l + cherryCount r + (if nl l + nl r = 2 then 1 else 0) := by
  have hl := one_le_nl l; have hr := one_le_nl r
  rcases l with a | ⟨l1, l2⟩ <;> rcases r with b | ⟨r1, r2⟩
  · simp [cherryCount]
  · have := one_le_nl r1; have := one_le_nl r2
    rw [cherryCount_node]; simp; omega
  · have := one_le_nl l1; have := one_le_nl l2
    rw [cherryCount_node]; simp; omega
  · have := one_le_nl l1; have := one_le_nl l2; have := one_le_nl r1; have := one_le_nl r2
    rw [cherryCount_node]; simp; omega

private theorem relSum_cherry (α : ℝ) (lab : ℕ) : ∀ t : PlaneTree ℕ,
    relSum α lab (fun x => (cherryCount x : ℝ)) t =
      (nl t - α) * cherryCount t + (1 - α) * (nl t - 2 * cherryCount t)
  | .leaf a => by rw [relSum_leaf]; simp [cherryCount]
  | .node l r => by
    rw [relSum_node]
    have hL : relSum α lab (fun x => (cherryCount (.node x r) : ℝ)) l =
        relSum α lab (fun x => (cherryCount x : ℝ) + cherryCount r) l := by
      apply relSum_congr; intro q hq
      rw [cherryCount_node, ite_eq_right (by simp [not_isLeaf_attachRel lab l q hq])]
      push_cast; ring
    have hR : relSum α lab (fun x => (cherryCount (.node l x) : ℝ)) r =
        relSum α lab (fun x => (cherryCount l : ℝ) + cherryCount x) r := by
      apply relSum_congr; intro q hq
      rw [cherryCount_node, ite_eq_right (by simp [not_isLeaf_attachRel lab r q hq])]
      push_cast; ring
    have hT : (cherryCount (.node (.node l r) (.leaf lab)) : ℝ) = cherryCount (.node l r) := by
      rw [cherryCount_node, ite_eq_right (by simp)]; simp
    rw [hL, hR, hT, relSum_add, relSum_add, relSum_const, relSum_const, relSum_cherry α lab l,
      relSum_cherry α lab r, cherryCount_node_real]
    have hl := one_le_nl l; have hr := one_le_nl r
    split_ifs with h2
    · -- a cherry: both sides are leaves
      rcases l with a | ⟨l1, l2⟩ <;> rcases r with b | ⟨r1, r2⟩
      · simp [cherryCount]; ring
      · have := one_le_nl r1; have := one_le_nl r2; simp at h2; omega
      · have := one_le_nl l1; have := one_le_nl l2; simp at h2; omega
      · have := one_le_nl l1; have := one_le_nl r1; have := one_le_nl l2; simp at h2; omega
    · push_cast [nl_node]; ring

private theorem relSum_pitchfork (α : ℝ) (lab : ℕ) : ∀ t : PlaneTree ℕ,
    relSum α lab (fun x => (pitchforkCount x : ℝ)) t =
      (nl t - α) * pitchforkCount t + (2 - α) * cherryCount t - (3 - 2 * α) * pitchforkCount t
  | .leaf a => by rw [relSum_leaf]; simp [pitchforkCount_node, cherryCount]
  | .node l r => by
    rw [relSum_node]
    have hL : relSum α lab (fun x => (pitchforkCount (.node x r) : ℝ)) l =
        relSum α lab (fun x => ((if nl l + 1 + nl r = 3 then 1 else 0 : ℕ) : ℝ) +
          (pitchforkCount x + pitchforkCount r)) l := by
      apply relSum_congr; intro q hq
      rw [pitchforkCount_node, nl_attachRel lab l q hq]; push_cast; ring
    have hR : relSum α lab (fun x => (pitchforkCount (.node l x) : ℝ)) r =
        relSum α lab (fun x => ((if nl l + (nl r + 1) = 3 then 1 else 0 : ℕ) : ℝ) +
          (pitchforkCount l + pitchforkCount x)) r := by
      apply relSum_congr; intro q hq
      rw [pitchforkCount_node, nl_attachRel lab r q hq]; push_cast; ring
    have hT : (pitchforkCount (.node (.node l r) (.leaf lab)) : ℝ) =
        ((if nl l + nl r + 1 = 3 then 1 else 0 : ℕ) : ℝ) + pitchforkCount (.node l r) := by
      rw [pitchforkCount_node]; simp
    rw [hL, hR, hT, relSum_add, relSum_add, relSum_add, relSum_add, relSum_const, relSum_const,
      relSum_const, relSum_const, relSum_pitchfork α lab l, relSum_pitchfork α lab r,
      cherryCount_node_real, pitchforkCount_node]
    have hl := one_le_nl l; have hr := one_le_nl r
    by_cases h2 : nl l + nl r = 2
    · rcases l with a | ⟨l1, l2⟩ <;> rcases r with b | ⟨r1, r2⟩
      · simp [cherryCount, pitchforkCount]; ring
      · have := one_le_nl r1; have := one_le_nl r2; simp at h2; omega
      · have := one_le_nl l1; have := one_le_nl l2; simp at h2; omega
      · have := one_le_nl l1; have := one_le_nl r1; have := one_le_nl l2; simp at h2; omega
    · by_cases h3 : nl l + nl r = 3
      · have e1 : ¬ (nl l + 1 + nl r = 3) := by omega
        have e2 : ¬ (nl l + (nl r + 1) = 3) := by omega
        have e3 : ¬ (nl l + nl r + 1 = 3) := by omega
        have h3' : (nl l : ℝ) + nl r = 3 := by exact_mod_cast h3
        rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right h2, ite_eq_left h3]
        push_cast [nl_node]
        linear_combination (-1 : ℝ) * h3'
      · have e1 : ¬ (nl l + 1 + nl r = 3) := by omega
        have e2 : ¬ (nl l + (nl r + 1) = 3) := by omega
        have e3 : ¬ (nl l + nl r + 1 = 3) := by omega
        rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right h2, ite_eq_right h3]
        push_cast [nl_node]
        ring

private theorem pitch_attachRel (lab : ℕ) : ∀ (t : PlaneTree ℕ), ∀ q ∈ relEdges t,
    pitchforkCount t ≤ pitchforkCount (attachRel t lab q) + 1 ∧
      pitchforkCount (attachRel t lab q) ≤ pitchforkCount t + 1 ∧
      (nl t ≤ 2 → pitchforkCount t ≤ pitchforkCount (attachRel t lab q)) ∧
      (nl t ≤ 1 → pitchforkCount (attachRel t lab q) = pitchforkCount t)
  | .leaf a, q, hq => by
    simp only [relEdges, List.mem_singleton] at hq; subst hq; simp [attachRel, pitchforkCount_node]
  | .node l r, q, hq => by
    have hl := one_le_nl l; have hr := one_le_nl r
    simp only [relEdges, List.mem_cons, List.mem_append, List.mem_map] at hq
    rcases hq with rfl | ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · simp only [attachRel]; rw [pitchforkCount_node (.node l r) (.leaf lab)]
      simp only [nl_node, nl_leaf, pitchforkCount_leaf]
      split_ifs <;> omega
    · rw [attachRel_node_false, pitchforkCount_node, pitchforkCount_node,
        nl_attachRel lab l q' hq']
      have ih := pitch_attachRel lab l q' hq'
      simp only [nl_node]
      split_ifs <;> omega
    · rw [attachRel_node_true, pitchforkCount_node, pitchforkCount_node,
        nl_attachRel lab r q' hq']
      have ih := pitch_attachRel lab r q' hq'
      simp only [nl_node]
      split_ifs <;> omega

section Sel

open MeasureTheory Set

private theorem measurable_selectFrom : ∀ (L : List (ℝ × EdgePos)) (c : ℝ),
    Measurable (fun t => selectFrom L c t)
  | [], c => by simp only [selectFrom]; exact measurable_const
  | [(w, e)], c => by simp only [selectFrom]; exact measurable_const
  | (w, e) :: (w', e') :: rest, c => by
    have ih := measurable_selectFrom ((w', e') :: rest) (c + w)
    simp only [selectFrom]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ih

private theorem selectFrom_mem : ∀ (L : List (ℝ × EdgePos)), L ≠ [] → ∀ (c t : ℝ),
    ∃ we ∈ L, selectFrom L c t = we.2
  | [], h, _, _ => absurd rfl h
  | [(w, e)], _, c, t => ⟨(w, e), by simp, by simp [selectFrom]⟩
  | (w, e) :: (w', e') :: rest, _, c, t => by
    simp only [selectFrom]
    split_ifs
    · exact ⟨(w, e), by simp, rfl⟩
    · obtain ⟨we, hwe, h⟩ := selectFrom_mem ((w', e') :: rest) (by simp) (c + w) t
      exact ⟨we, List.mem_cons_of_mem _ hwe, h⟩

private theorem intervalIntegrable_selectFrom (g : EdgePos → ℝ) (L : List (ℝ × EdgePos))
    (hL : L ≠ []) (c a b : ℝ) :
    IntervalIntegrable (fun t => g (selectFrom L c t)) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := (L.map fun we => |g we.2|).sum) (by simp)
    ((measurable_from_top.comp (measurable_selectFrom L c)).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall (fun t => ?_)
  obtain ⟨we, hwe, h⟩ := selectFrom_mem L hL c t
  rw [h, Real.norm_eq_abs]
  exact List.single_le_sum (fun x _ => by simp only [List.mem_map] at *; grind [abs_nonneg])
    _ (List.mem_map.mpr ⟨we, hwe, rfl⟩)

private theorem integral_selectFrom (g : EdgePos → ℝ) : ∀ (L : List (ℝ × EdgePos)), L ≠ [] →
    (∀ we ∈ L, 0 ≤ we.1) → ∀ c : ℝ,
    ∫ t in c..(c + (L.map Prod.fst).sum), g (selectFrom L c t) =
      (L.map (fun we => we.1 * g we.2)).sum
  | [], h, _, _ => absurd rfl h
  | [(w, e)], _, _, c => by simp [selectFrom]
  | (w, e) :: (w', e') :: rest, _, hpos, c => by
    have hw : 0 ≤ w := hpos (w, e) (by simp)
    have hrest : ∀ we ∈ (w', e') :: rest, 0 ≤ we.1 := fun we h => hpos we (by simp [h])
    have hS' : 0 ≤ (((w', e') :: rest).map Prod.fst).sum :=
      List.sum_nonneg (fun x hx => by
        obtain ⟨we, hwe, rfl⟩ := List.mem_map.mp hx; exact hrest we hwe)
    have ih := integral_selectFrom g ((w', e') :: rest) (by simp) hrest (c + w)
    set S' := (((w', e') :: rest).map Prod.fst).sum with hS'def
    have hsum : (((w, e) :: (w', e') :: rest).map Prod.fst).sum = w + S' := by
      simp [hS'def]
    rw [hsum, show c + (w + S') = (c + w) + S' by ring]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_selectFrom g _ (by simp) c c (c + w))
      (intervalIntegrable_selectFrom g _ (by simp) c (c + w) (c + w + S'))]
    have h1 : ∫ t in c..(c + w), g (selectFrom ((w, e) :: (w', e') :: rest) c t) = w * g e := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => g e)]
      · simp
      · filter_upwards [Measure.ae_ne volume (c + w)] with t ht hmem
        rw [uIoc_of_le (by linarith)] at hmem
        have : t < c + w := lt_of_le_of_ne hmem.2 ht
        simp only [selectFrom]
        rw [ite_eq_left (by linarith)]
    have h2 : ∫ t in (c + w)..(c + w + S'), g (selectFrom ((w, e) :: (w', e') :: rest) c t) =
        ∫ t in (c + w)..(c + w + S'), g (selectFrom ((w', e') :: rest) (c + w) t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      simp only [selectFrom]
      rw [ite_eq_right (by linarith [ht.1])]
    rw [h1, h2, ih]
    simp

end Sel

section Link

open MeasureTheory Set

private theorem relEdges_eq_cons (t : PlaneTree ℕ) : relEdges t = [] :: (relEdges t).tail := by
  cases t <;> rfl

private theorem allEdgesAux_eq : ∀ (t : PlaneTree ℕ) (p : List Bool),
    allEdgesAux p t = (relEdges t).tail.map (fun q => EdgePos.down (p ++ q))
  | .leaf _, p => rfl
  | .node l r, p => by
    have hl := allEdgesAux_eq l (p ++ [false])
    have hr := allEdgesAux_eq r (p ++ [true])
    simp only [allEdgesAux, relEdges, List.tail_cons]
    conv_rhs => rw [relEdges_eq_cons l, relEdges_eq_cons r]
    simp only [List.map_cons, List.map_append, List.map_map, hl, hr, Function.comp_def,
      List.append_assoc, List.cons_append, List.nil_append]

private theorem allEdges_sum (α : ℝ) (lab : ℕ) (f : PlaneTree ℕ → ℝ) (l r : PlaneTree ℕ) :
    ((allEdges (.node l r)).map
        (fun e => edgeWeight (isPendant (.node l r) e) α * f (attach (.node l r) e lab))).sum =
      relSum α lab f (.node l r) := by
  rw [relSum_node]
  simp only [allEdges, allEdgesAux_eq, relEdges, List.tail_cons, List.map_cons, List.map_append,
    List.map_map, List.sum_cons, List.sum_append, add_assoc]
  have h0 : isPendant (.node l r) .root = false := rfl
  rw [h0]
  simp only [edgeWeight, Bool.false_eq_true, ↓reduceIte, attach]
  congr 2
  · unfold relSum; congr 1; apply List.map_congr_left; intro q _
    simp only [Function.comp, List.nil_append]
    rw [← attachRel_node_false]; rfl
  · unfold relSum; congr 1; apply List.map_congr_left; intro q _
    simp only [Function.comp, List.nil_append]
    rw [← attachRel_node_true]; rfl

private theorem nl_pos_sub (t : PlaneTree ℕ) (ht : ¬ IsLeaf t) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    0 < (nl t : ℝ) - α := by
  rcases t with a | ⟨l, r⟩
  · exact absurd (isLeaf_leaf a) ht
  · have := one_le_nl l; have := one_le_nl r
    have h2 : (2 : ℝ) ≤ nl (.node l r) := by
      exact_mod_cast (by simp only [nl_node]; omega : 2 ≤ nl (.node l r))
    linarith [hα.2]

private theorem integral_selectEdge (t : PlaneTree ℕ) (ht : ¬ IsLeaf t) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (lab : ℕ) (f : PlaneTree ℕ → ℝ) :
    ∫ u : unitInterval, f (attach t (selectEdge t α u) lab) =
      relSum α lab f t / (nl t - α) := by
  rcases t with a | ⟨l, r⟩
  · exact absurd (isLeaf_leaf a) ht
  have htot := nl_pos_sub (.node l r) ht α hα
  set L := (allEdges (.node l r)).map (fun e => (edgeWeight (isPendant (.node l r) e) α, e))
    with hL
  have hLne : L ≠ [] := by simp [hL, allEdges]
  have hLpos : ∀ we ∈ L, 0 ≤ we.1 := by
    intro we hwe
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hwe
    unfold edgeWeight; split_ifs <;> linarith [hα.1, hα.2]
  have hsumw : (L.map Prod.fst).sum = (nl (.node l r) : ℝ) - α := by
    have e1 : L.map Prod.fst = (allEdges (.node l r)).map (fun e =>
        edgeWeight (isPendant (.node l r) e) α *
          (fun _ => (1 : ℝ)) (attach (.node l r) e lab)) := by
      simp [hL, List.map_map, Function.comp_def]
    rw [e1]; exact (allEdges_sum α lab (fun _ => 1) l r).trans (relSum_one α lab _)
  have hsumf : (L.map (fun we => we.1 * f (attach (.node l r) we.2 lab))).sum =
      relSum α lab f (.node l r) := by
    have e2 : L.map (fun we => we.1 * f (attach (.node l r) we.2 lab)) =
        (allEdges (.node l r)).map (fun e =>
          edgeWeight (isPendant (.node l r) e) α * f (attach (.node l r) e lab)) := by
      simp [hL, List.map_map, Function.comp_def]
    rw [e2]; exact allEdges_sum α lab f l r
  set G : ℝ → ℝ := fun x => f (attach (.node l r) (selectFrom L 0 x) lab) with hG
  have hsel : ∀ u : ℝ, f (attach (.node l r) (selectEdge (.node l r) α u) lab) =
      G (u * ((nl (.node l r) : ℝ) - α)) := by
    intro u; simp only [hG, selectEdge, hL, nl]
  -- pass from the unit interval to `[0, 1]`
  have hI : ∫ u : unitInterval, f (attach (.node l r) (selectEdge (.node l r) α u) lab) =
      ∫ x in (0 : ℝ)..1, G (x * ((nl (.node l r) : ℝ) - α)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    rw [← (unitInterval.measurePreserving_coe).integral_comp
      (MeasurableEmbedding.subtype_coe measurableSet_Icc)]
    simp only [hsel]
  rw [hI, intervalIntegral.integral_comp_mul_right _ (ne_of_gt htot), zero_mul, one_mul]
  have := integral_selectFrom (fun e => f (attach (.node l r) e lab)) L hLne hLpos 0
  rw [zero_add, hsumw, hsumf] at this
  rw [smul_eq_mul, this]
  field_simp

end Link

section Steps

private theorem selectEdge_mem (t : PlaneTree ℕ) (α u : ℝ) : selectEdge t α u ∈ allEdges t := by
  unfold selectEdge
  obtain ⟨we, hwe, h⟩ := selectFrom_mem
    ((allEdges t).map (fun e => (edgeWeight (isPendant t e) α, e))) (by simp [allEdges]) 0
    (u * ((Multiset.card t.leaves : ℝ) - α))
  rw [h]
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hwe
  exact he

private theorem attach_eq_attachRel (l r : PlaneTree ℕ) (lab : ℕ) (e : EdgePos)
    (he : e ∈ allEdges (.node l r)) :
    ∃ q ∈ relEdges (.node l r), attach (.node l r) e lab = attachRel (.node l r) lab q := by
  simp only [allEdges, allEdgesAux_eq, List.mem_cons, List.mem_map] at he
  rcases he with rfl | ⟨q, hq, rfl⟩
  · exact ⟨[], by simp [relEdges], rfl⟩
  · refine ⟨q, List.mem_of_mem_tail hq, ?_⟩
    simp only [relEdges, List.tail_cons, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨q', _, rfl⟩ | ⟨q', _, rfl⟩ <;> rfl

private theorem nl_fordTreeAux {Ω : Type*} (α : ℝ) (U : ℕ → Ω → unitInterval) (k : ℕ) (ω : Ω) :
    nl (fordTreeAux α U k ω) = k + 2 ∧ ¬ IsLeaf (fordTreeAux α U k ω) := by
  induction k with
  | zero => exact ⟨by simp [fordTreeAux, initTree], by simp [fordTreeAux, initTree]⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [fordTreeAux]
    set t := fordTreeAux α U k ω
    rcases ht : t with a | ⟨l, r⟩
    · rw [ht] at h2; exact absurd (isLeaf_leaf a) h2
    · rw [ht] at h1
      obtain ⟨q, hq, hEq⟩ := attach_eq_attachRel l r (k + 3) _ (selectEdge_mem (.node l r) α _)
      rw [hEq, nl_attachRel _ _ q hq, h1]
      exact ⟨rfl, attachRel_node_ne_leaf l r _ q⟩

end Steps

section Bounds

private theorem fordMu_facts (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ fordMu α ∧ fordMu α ≤ 1 / 3 ∧ fordMu α * (3 - 2 * α) = 1 - α := by
  have h3 : 0 < 3 - 2 * α := by linarith [hα.2]
  refine ⟨div_nonneg (by linarith [hα.2]) h3.le, ?_, ?_⟩
  · rw [fordMu, div_le_iff₀ h3]; linarith [hα.1]
  · rw [fordMu]; exact div_mul_cancel₀ _ (ne_of_gt h3)

private theorem nl_ge_two (t : PlaneTree ℕ) (ht : ¬ IsLeaf t) : 2 ≤ nl t := by
  rcases t with a | ⟨l, r⟩
  · exact absurd (isLeaf_leaf a) ht
  · have := one_le_nl l; have := one_le_nl r; simp; omega

private theorem relSum_sq_le_one (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (lab : ℕ) (t : PlaneTree ℕ)
    (g : PlaneTree ℕ → ℝ) (c : ℝ) (hg : ∀ q ∈ relEdges t, |g (attachRel t lab q)| ≤ c) :
    relSum α lab (fun y => g y ^ 2) t ≤ c ^ 2 * (nl t - α) := by
  rw [← relSum_const]
  apply relSum_le α lab hα
  intro q hq
  have h := hg q hq
  have hc : 0 ≤ c := le_trans (abs_nonneg _) h
  nlinarith [abs_nonneg (g (attachRel t lab q)), sq_abs (g (attachRel t lab q))]

private theorem bound_X (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (lab : ℕ) (t : PlaneTree ℕ)
    (ht : ¬ IsLeaf t) :
    relSum α lab (fun y => ((cherryCount y : ℝ) - fordMu α * (nl t + 1)) ^ 2) t ≤
      (nl t - α) * (((cherryCount t : ℝ) - fordMu α * nl t) ^ 2 + 9) := by
  obtain ⟨hμ0, hμ1, hμ3⟩ := fordMu_facts α hα
  set μ := fordMu α
  set m : ℝ := (nl t : ℝ)
  set c : ℝ := (cherryCount t : ℝ)
  set x : ℝ := c - μ * m with hx
  have hm2 : (2 : ℝ) ≤ m := by change (2 : ℝ) ≤ (nl t : ℝ); exact_mod_cast nl_ge_two t ht
  have hcm : c ≤ m := by
    change (cherryCount t : ℝ) ≤ (nl t : ℝ); exact_mod_cast cherryCount_le t
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hfun : (fun y => ((cherryCount y : ℝ) - μ * (m + 1)) ^ 2) =
      fun y => (fun _ => x ^ 2) y + ((fun y => (2 * x) * ((cherryCount y : ℝ) + -(c + μ))) y +
        (fun y => ((cherryCount y : ℝ) - c - μ) ^ 2) y) := by
    funext y; simp only [hx]; ring
  rw [hfun, relSum_add, relSum_add, relSum_const, relSum_mul, relSum_add, relSum_const,
    relSum_cherry]
  have hsq : relSum α lab (fun y => ((cherryCount y : ℝ) - c - μ) ^ 2) t ≤ 1 ^ 2 * (m - α) := by
    apply relSum_sq_le_one α hα lab t _ 1
    intro q hq
    rcases cherry_attachRel lab t q hq with h | h <;> rw [h] <;> push_cast <;>
      rw [abs_le] <;> constructor <;> linarith
  have hW : m / 2 ≤ m - α := by linarith [hα.2]
  have key : 2 * x * ((m - α) * c + (1 - α) * (m - 2 * c) + -(c + μ) * (m - α)) =
      -4 * (1 - α) * x ^ 2 + 2 * μ * α * x := by
    simp only [hx]; linear_combination (-2 * (c - μ * m) * m) * hμ3
  have hxabs : -m ≤ x ∧ x ≤ m := by
    constructor <;> nlinarith [mul_nonneg hμ0 (by linarith : (0:ℝ) ≤ m)]
  have hlin : 2 * μ * α * x ≤ 8 * (m - α) := by
    have h1 : μ * α ≤ 1 / 3 := by nlinarith [hα.1, hα.2]
    have h2 : 0 ≤ μ * α := mul_nonneg hμ0 hα.1
    nlinarith [hxabs.1, hxabs.2]
  have hneg : -4 * (1 - α) * x ^ 2 ≤ 0 := by
    have : 0 ≤ 1 - α := by linarith [hα.2]
    nlinarith [sq_nonneg x]
  nlinarith [hsq, key, hlin, hneg]

private theorem bound_Z (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (lab : ℕ) (t : PlaneTree ℕ) :
    relSum α lab (fun y => ((pitchforkCount y : ℝ) - (cherryCount y : ℝ) / 2) ^ 2) t ≤
      (nl t - α) * (((pitchforkCount t : ℝ) - (cherryCount t : ℝ) / 2) ^ 2 + 9 / 4) +
        3 / 4 * ((cherryCount t : ℝ) - fordMu α * nl t) ^ 2 := by
  obtain ⟨hμ0, hμ1, hμ3⟩ := fordMu_facts α hα
  set μ := fordMu α
  set m : ℝ := (nl t : ℝ)
  set c : ℝ := (cherryCount t : ℝ)
  set a : ℝ := (pitchforkCount t : ℝ)
  set z : ℝ := a - c / 2 with hz
  set x : ℝ := c - μ * m with hx
  have hfun : (fun y => ((pitchforkCount y : ℝ) - (cherryCount y : ℝ) / 2) ^ 2) =
      fun y => (fun _ => z ^ 2) y + ((fun y => (2 * z) * ((pitchforkCount y : ℝ) +
        ((-1 / 2) * (cherryCount y : ℝ) + -z))) y +
        (fun y => (((pitchforkCount y : ℝ) - a) - ((cherryCount y : ℝ) - c) / 2) ^ 2) y) := by
    funext y; simp only [hz]; ring
  rw [hfun, relSum_add, relSum_add, relSum_const, relSum_mul, relSum_add, relSum_add,
    relSum_mul, relSum_const, relSum_cherry, relSum_pitchfork]
  have hsq : relSum α lab (fun y => (((pitchforkCount y : ℝ) - a) -
      ((cherryCount y : ℝ) - c) / 2) ^ 2) t ≤ (3 / 2) ^ 2 * (m - α) := by
    apply relSum_sq_le_one α hα lab t _ (3 / 2)
    intro q hq
    obtain ⟨p1, p2, -, -⟩ := pitch_attachRel lab t q hq
    have hp1 : (pitchforkCount t : ℝ) ≤ pitchforkCount (attachRel t lab q) + 1 := by
      exact_mod_cast p1
    have hp2 : (pitchforkCount (attachRel t lab q) : ℝ) ≤ pitchforkCount t + 1 := by
      exact_mod_cast p2
    rcases cherry_attachRel lab t q hq with h | h <;> rw [h] <;> push_cast <;>
      rw [abs_le] <;> constructor <;> linarith
  have key : 2 * z * ((m - α) * a + (2 - α) * c - (3 - 2 * α) * a +
      (-1 / 2 * ((m - α) * c + (1 - α) * (m - 2 * c)) + -z * (m - α))) =
      (3 - 2 * α) * (z * x - 2 * z ^ 2) := by
    simp only [hz, hx]; linear_combination ((a - c / 2) * m) * hμ3
  have hfin : (3 - 2 * α) * (z * x - 2 * z ^ 2) ≤ 3 / 4 * x ^ 2 := by
    have h1 : 0 ≤ 3 - 2 * α := by linarith [hα.2]
    have h2 : 3 - 2 * α ≤ 3 := by linarith [hα.1]
    nlinarith [sq_nonneg (z - x / 2), sq_nonneg z, sq_nonneg x, mul_nonneg h1 (sq_nonneg z),
      mul_nonneg h1 (sq_nonneg (z - x / 2))]
  nlinarith [hsq, key, hfin]

end Bounds

section SLLN

open MeasureTheory Filter Topology

private theorem abs_sub_le_mul {Y : ℕ → ℝ} {L : ℝ} (h : ∀ k, |Y (k + 1) - Y k| ≤ L) (a : ℕ) :
    ∀ d : ℕ, |Y (a + d) - Y a| ≤ L * d
  | 0 => by simp
  | d + 1 => by
    have ih := abs_sub_le_mul h a d
    have h1 := h (a + d)
    calc |Y (a + (d + 1)) - Y a| ≤ |Y (a + d + 1) - Y (a + d)| + |Y (a + d) - Y a| := by
          rw [← add_assoc]; exact abs_sub_le _ _ _
      _ ≤ L + L * d := add_le_add h1 ih
      _ = L * ((d + 1 : ℕ) : ℝ) := by push_cast; ring

private theorem ae_tendsto_div_of_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (L K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hint : ∀ k, Integrable (fun ω => Y k ω ^ 2) P)
    (hmom : ∀ k, ∫ ω, Y k ω ^ 2 ∂P ≤ K * (k + 1))
    (hinc : ∀ k ω, |Y (k + 1) ω - Y k ω| ≤ L) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => Y k ω / (k + 1)) atTop (𝓝 0) := by
  have hBC : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ω ∉ {ω | (1 / ((j : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2 ≤ |Y ((n + 1) ^ 2) ω|} := by
    intro j
    apply ae_eventually_notMem
    set ε : ℝ := 1 / ((j : ℝ) + 1) with hε
    have hεpos : 0 < ε := by positivity
    set c : ℝ := 2 * K / ε ^ 2 with hc
    have hbound : ∀ n : ℕ, P {ω | ε * ((n : ℝ) + 1) ^ 2 ≤ |Y ((n + 1) ^ 2) ω|} ≤
        ENNReal.ofReal (c * (1 / ((n : ℝ) + 1) ^ 2)) := by
      intro n
      set A : ℝ := (ε * ((n : ℝ) + 1) ^ 2) ^ 2 with hA
      have hApos : 0 < A := by positivity
      have hsub : {ω | ε * ((n : ℝ) + 1) ^ 2 ≤ |Y ((n + 1) ^ 2) ω|} ⊆
          {ω | A ≤ Y ((n + 1) ^ 2) ω ^ 2} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at *
        have h0 : 0 ≤ ε * ((n : ℝ) + 1) ^ 2 := by positivity
        calc A = (ε * ((n : ℝ) + 1) ^ 2) ^ 2 := rfl
          _ ≤ |Y ((n + 1) ^ 2) ω| ^ 2 := pow_le_pow_left₀ h0 hω 2
          _ = Y ((n + 1) ^ 2) ω ^ 2 := sq_abs _
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall (fun ω => sq_nonneg (Y ((n + 1) ^ 2) ω)))
        (hint ((n + 1) ^ 2)) A
      have hm := hmom ((n + 1) ^ 2)
      have hreal : (P {ω | A ≤ Y ((n + 1) ^ 2) ω ^ 2}).toReal ≤
          c * (1 / ((n : ℝ) + 1) ^ 2) := by
        set p := (P {ω | A ≤ Y ((n + 1) ^ 2) ω ^ 2}).toReal
        have h1 : A * p ≤ K * ((((n + 1) ^ 2 : ℕ) : ℝ) + 1) := le_trans hmk hm
        push_cast at h1
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have h2 : K * (((n : ℝ) + 1) ^ 2 + 1) ≤ K * (2 * ((n : ℝ) + 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hK; nlinarith
        have h3 : A * p ≤ K * (2 * ((n : ℝ) + 1) ^ 2) := le_trans h1 h2
        rw [hc, hA] at *
        rw [show 2 * K / ε ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) =
          K * (2 * ((n : ℝ) + 1) ^ 2) / (ε * ((n : ℝ) + 1) ^ 2) ^ 2 by field_simp]
        rw [le_div_iff₀ hApos]
        linarith
      calc P {ω | ε * ((n : ℝ) + 1) ^ 2 ≤ |Y ((n + 1) ^ 2) ω|}
          ≤ P {ω | A ≤ Y ((n + 1) ^ 2) ω ^ 2} := measure_mono hsub
        _ = ENNReal.ofReal (P {ω | A ≤ Y ((n + 1) ^ 2) ω ^ 2}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (c * (1 / ((n : ℝ) + 1) ^ 2)) := ENNReal.ofReal_le_ofReal hreal
    have hsum : Summable (fun n : ℕ => c * (1 / ((n : ℝ) + 1) ^ 2)) := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      refine Summable.mul_left c (h.congr (fun n => ?_))
      push_cast; ring
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  rw [← ae_all_iff] at hBC
  filter_upwards [hBC] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hδ)
  obtain ⟨N0, hN0⟩ := (hω j).exists_forall_of_atTop
  obtain ⟨R, hR⟩ := exists_nat_gt (4 * L / δ)
  refine ⟨(max (N0 + 1) (R + 1)) ^ 2, fun k hk => ?_⟩
  set r := Nat.sqrt k with hr
  have hr0 : max (N0 + 1) (R + 1) ≤ r := Nat.le_sqrt'.mpr hk
  obtain ⟨n, hn⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hnN : N0 ≤ n := by omega
  have hRr : R + 1 ≤ r := le_trans (le_max_right _ _) hr0
  have hgood := hN0 n hnN
  simp only [not_le] at hgood
  have hrk : r ^ 2 ≤ k := Nat.sqrt_le' k
  have hkr : k < (r + 1) ^ 2 := Nat.lt_succ_sqrt' k
  obtain ⟨d, hkd⟩ : ∃ d, k = r ^ 2 + d := ⟨k - r ^ 2, by omega⟩
  have hd : d ≤ 2 * r := by nlinarith
  have htel := abs_sub_le_mul (Y := fun k => Y k ω) (fun k => hinc k ω) (r ^ 2) d
  rw [← hkd] at htel
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hn' : ((n : ℝ) + 1) = r := by rw [hn]; push_cast; ring
  rw [hn', ← hn] at hgood
  have hYk : |Y k ω| < 1 / ((j : ℝ) + 1) * (r : ℝ) ^ 2 + L * (2 * r) := by
    have hdr : (d : ℝ) ≤ 2 * r := by exact_mod_cast hd
    calc |Y k ω| ≤ |Y k ω - Y (r ^ 2) ω| + |Y (r ^ 2) ω| := by
          have := abs_sub_abs_le_abs_sub (Y k ω) (Y (r ^ 2) ω); linarith
      _ < L * d + 1 / ((j : ℝ) + 1) * (r : ℝ) ^ 2 := by linarith
      _ ≤ 1 / ((j : ℝ) + 1) * (r : ℝ) ^ 2 + L * (2 * r) := by nlinarith
  have hk1 : (r : ℝ) ^ 2 ≤ (k : ℝ) + 1 := by
    have : ((r ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    push_cast at this; linarith
  have hr2pos : 0 < (r : ℝ) ^ 2 := by positivity
  have hLr : L * (2 * r) / (r : ℝ) ^ 2 ≤ δ / 2 := by
    have hRr' : (4 * L / δ) < r := lt_of_lt_of_le hR (by exact_mod_cast (by omega : R ≤ r))
    rw [div_le_iff₀ hr2pos]
    rw [div_lt_iff₀ hδ] at hRr'
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  calc |Y k ω| / ((k : ℝ) + 1)
      ≤ |Y k ω| / (r : ℝ) ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) hr2pos hk1
    _ < (1 / ((j : ℝ) + 1) * (r : ℝ) ^ 2 + L * (2 * r)) / (r : ℝ) ^ 2 :=
        div_lt_div_of_pos_right hYk hr2pos
    _ = 1 / ((j : ℝ) + 1) + L * (2 * r) / (r : ℝ) ^ 2 := by field_simp
    _ < δ := by linarith

end SLLN

section Prob

open MeasureTheory ProbabilityTheory Filter Topology Set

/-- The tree after `k` steps as a function of the noise sequence. -/
private noncomputable def treeOf (α : ℝ) (k : ℕ) (v : ℕ → unitInterval) : PlaneTree ℕ :=
  fordTreeAux α (fun i (w : ℕ → unitInterval) => w i) k v

private theorem fordTreeAux_eq_treeOf {Ω : Type*} (α : ℝ) (U : ℕ → Ω → unitInterval) (k : ℕ)
    (ω : Ω) : fordTreeAux α U k ω = treeOf α k (fun i => U i ω) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [fordTreeAux, treeOf] at *; rw [ih]

private theorem treeOf_congr (α : ℝ) : ∀ (k : ℕ) (v w : ℕ → unitInterval),
    (∀ i < k + 2, v i = w i) → treeOf α k v = treeOf α k w
  | 0, _, _, _ => rfl
  | k + 1, v, w, h => by
    have ih := treeOf_congr α k v w (fun i hi => h i (by omega))
    simp only [treeOf, fordTreeAux] at *
    rw [ih, h (k + 2) (by omega)]

/-- One step of the model. -/
private noncomputable def stepFn (α : ℝ) (lab : ℕ) (p : PlaneTree ℕ × unitInterval) :
    PlaneTree ℕ :=
  attach p.1 (selectEdge p.1 α p.2) lab

private theorem measurable_stepFn (α : ℝ) (lab : ℕ) : Measurable (stepFn α lab) := by
  apply measurable_from_prod_countable_right
  intro t
  have h1 : Measurable (fun u : unitInterval => selectEdge t α u) := by
    unfold selectEdge
    exact (measurable_selectFrom _ 0).comp
      ((continuous_subtype_val.measurable).mul_const _)
  exact (measurable_from_top (f := fun e => attach t e lab)).comp h1

private theorem measurable_treeOf (α : ℝ) : ∀ k, Measurable (treeOf α k)
  | 0 => measurable_const
  | k + 1 => by
    have : treeOf α (k + 1) = stepFn α (k + 3) ∘ (fun v => (treeOf α k v, v (k + 2))) := by
      funext v; rfl
    rw [this]
    exact (measurable_stepFn α (k + 3)).comp
      ((measurable_treeOf α k).prodMk (measurable_pi_apply (k + 2)))

/-- Extension of a finite family of noise values by zero. -/
private noncomputable def extendNoise (k : ℕ) (w : Finset.range (k + 2) → unitInterval) :
    ℕ → unitInterval :=
  fun i => if h : i ∈ Finset.range (k + 2) then w ⟨i, h⟩ else 0

private theorem measurable_extendNoise (k : ℕ) : Measurable (extendNoise k) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ Finset.range (k + 2)
  · simp only [extendNoise, h, dite_true]; exact measurable_pi_apply _
  · simp only [extendNoise, h, dite_false]; exact measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → unitInterval}

omit [MeasurableSpace Ω] in
private theorem fordTreeAux_eq_extend (α : ℝ) (k : ℕ) (ω : Ω) :
    fordTreeAux α U k ω =
      treeOf α k (extendNoise k (fun i : Finset.range (k + 2) => U i ω)) := by
  rw [fordTreeAux_eq_treeOf]
  apply treeOf_congr
  intro i hi
  simp [extendNoise, Finset.mem_range.mpr hi]

omit [IsProbabilityMeasure P] in
private theorem indepFun_tree_noise (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P)
    (α : ℝ) (k : ℕ) : IndepFun (fordTreeAux α U k) (U (k + 2)) P := by
  have h := hU.indepFun_finset₀ (Finset.range (k + 2)) {k + 2}
    (by simp) (fun i => (hunif i).aemeasurable)
  have hc := h.comp ((measurable_treeOf α k).comp (measurable_extendNoise k))
    (measurable_pi_apply (⟨k + 2, Finset.mem_singleton_self _⟩ : ({k + 2} : Finset ℕ)))
  have e1 : ((treeOf α k ∘ extendNoise k) ∘ fun ω (i : Finset.range (k + 2)) => U i ω) =
      fordTreeAux α U k := by
    funext ω; simp [fordTreeAux_eq_extend]
  rw [e1] at hc
  exact hc

omit [IsProbabilityMeasure P] in
private theorem aemeasurable_tree (hunif : ∀ n, HasLaw (U n) volume P) (α : ℝ) (k : ℕ) :
    AEMeasurable (fordTreeAux α U k) P := by
  have : fordTreeAux α U k =
      (treeOf α k ∘ extendNoise k) ∘ (fun ω (i : Finset.range (k + 2)) => U i ω) := by
    funext ω; simp [fordTreeAux_eq_extend]
  rw [this]
  exact ((measurable_treeOf α k).comp (measurable_extendNoise k)).comp_aemeasurable
    (AEMeasurable.of_eval (fun i => (hunif i).aemeasurable))

/-- **One-step expectation.** -/
private theorem integral_step (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (H : PlaneTree ℕ → ℝ) (B : ℝ)
    (hB : ∀ t, |H t| ≤ B) :
    ∫ ω, H (fordTreeAux α U (k + 1) ω) ∂P =
      ∫ ω, relSum α (k + 3) H (fordTreeAux α U k ω) / (nl (fordTreeAux α U k ω) - α) ∂P := by
  set X := fordTreeAux α U k
  have hX := aemeasurable_tree hunif α k
  have hY := (hunif (k + 2)).aemeasurable
  have hXY := indepFun_tree_noise hU hunif α k
  set F : PlaneTree ℕ × unitInterval → ℝ := fun p => H (stepFn α (k + 3) p) with hF
  have hFm : Measurable F := measurable_from_top.comp (measurable_stepFn α (k + 3))
  have e1 : (fun ω => H (fordTreeAux α U (k + 1) ω)) = fun ω => F (X ω, U (k + 2) ω) := by
    funext ω; rfl
  rw [e1]
  rw [← integral_map (hX.prodMk hY) hFm.aestronglyMeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hXY, (hunif (k + 2)).map_eq]
  have hFint : Integrable F ((P.map X).prod volume) :=
    Integrable.of_bound hFm.aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun p => by rw [Real.norm_eq_abs]; exact hB _))
  rw [integral_prod F hFint]
  have hinner : ∀ᵐ t ∂(P.map X), ∫ u, F (t, u) ∂volume =
      relSum α (k + 3) H t / (nl t - α) := by
    rw [ae_map_iff hX (MeasurableSet.of_discrete)]
    refine Filter.Eventually.of_forall (fun ω => ?_)
    exact integral_selectEdge (X ω) (nl_fordTreeAux α U k ω).2 α hα (k + 3) H
  rw [integral_congr_ae hinner, integral_map hX
    (measurable_from_top
      (f := fun t : PlaneTree ℕ => relSum α (k + 3) H t / (nl t - α))).aestronglyMeasurable]

omit [MeasurableSpace Ω] in
private theorem step_attachRel (α : ℝ) (k : ℕ) (ω : Ω) :
    ∃ q ∈ relEdges (fordTreeAux α U k ω),
      fordTreeAux α U (k + 1) ω = attachRel (fordTreeAux α U k ω) (k + 3) q := by
  have h2 := (nl_fordTreeAux α U k ω).2
  change ∃ q ∈ relEdges (fordTreeAux α U k ω), attach (fordTreeAux α U k ω)
    (selectEdge (fordTreeAux α U k ω) α (U (k + 2) ω)) (k + 3) = _
  rcases ht : fordTreeAux α U k ω with a | ⟨l, r⟩
  · rw [ht] at h2; exact absurd (isLeaf_leaf a) h2
  · exact attach_eq_attachRel l r (k + 3) _ (selectEdge_mem _ α _)

/-- Centred cherry count. -/
private noncomputable def Xs (α : ℝ) (U : ℕ → Ω → unitInterval) (k : ℕ) (ω : Ω) : ℝ :=
  (cherryCount (fordTreeAux α U k ω) : ℝ) - fordMu α * ((k : ℝ) + 2)

/-- Pitchforks minus half the cherries. -/
private noncomputable def Zs (α : ℝ) (U : ℕ → Ω → unitInterval) (k : ℕ) (ω : Ω) : ℝ :=
  (pitchforkCount (fordTreeAux α U k ω) : ℝ) - (cherryCount (fordTreeAux α U k ω) : ℝ) / 2

omit [MeasurableSpace Ω] in
private theorem Xs_inc (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (ω : Ω) :
    |Xs α U (k + 1) ω - Xs α U k ω| ≤ 1 := by
  obtain ⟨hμ0, hμ1, -⟩ := fordMu_facts α hα
  obtain ⟨q, hq, heq⟩ := step_attachRel (U := U) α k ω
  unfold Xs; rw [heq]
  rcases cherry_attachRel (k + 3) _ q hq with h | h <;> rw [h] <;> push_cast <;>
    rw [abs_le] <;> constructor <;> nlinarith

omit [MeasurableSpace Ω] in
private theorem Zs_inc (α : ℝ) (k : ℕ) (ω : Ω) : |Zs α U (k + 1) ω - Zs α U k ω| ≤ 3 / 2 := by
  obtain ⟨q, hq, heq⟩ := step_attachRel (U := U) α k ω
  unfold Zs; rw [heq]
  obtain ⟨p1, p2, -, -⟩ := pitch_attachRel (k + 3) _ q hq
  have hp1 : (pitchforkCount (fordTreeAux α U k ω) : ℝ) ≤
      pitchforkCount (attachRel (fordTreeAux α U k ω) (k + 3) q) + 1 := by exact_mod_cast p1
  have hp2 : (pitchforkCount (attachRel (fordTreeAux α U k ω) (k + 3) q) : ℝ) ≤
      pitchforkCount (fordTreeAux α U k ω) + 1 := by exact_mod_cast p2
  rcases cherry_attachRel (k + 3) _ q hq with h | h <;> rw [h] <;> push_cast <;>
    rw [abs_le] <;> constructor <;> linarith

private theorem integrable_tree (hunif : ∀ n, HasLaw (U n) volume P) (α : ℝ) (k : ℕ)
    (f : PlaneTree ℕ → ℝ) (B : ℝ) (hB : ∀ ω, |f (fordTreeAux α U k ω)| ≤ B) :
    Integrable (fun ω => f (fordTreeAux α U k ω)) P :=
  Integrable.of_bound
    ((measurable_from_top (f := f)).comp_aemeasurable
      (aemeasurable_tree hunif α k)).aestronglyMeasurable
    B (Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hB ω))

private theorem relSum_div_abs_le (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (lab : ℕ) (t : PlaneTree ℕ)
    (ht : ¬ IsLeaf t) (f : PlaneTree ℕ → ℝ) (B : ℝ) (hB : ∀ y, |f y| ≤ B) :
    |relSum α lab f t / (nl t - α)| ≤ B := by
  have hW := nl_pos_sub t ht α hα
  have h1 : relSum α lab f t ≤ relSum α lab (fun _ => B) t :=
    relSum_le α lab hα _ _ t (fun q _ => (abs_le.mp (hB _)).2)
  have h2 : relSum α lab (fun _ => -B) t ≤ relSum α lab f t :=
    relSum_le α lab hα _ _ t (fun q _ => (abs_le.mp (hB _)).1)
  rw [relSum_const] at h1 h2
  rw [abs_div, abs_of_pos hW, div_le_iff₀ hW, abs_le]
  constructor <;> linarith

private theorem moment_X (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : ∀ k : ℕ, ∫ ω, Xs α U k ω ^ 2 ∂P ≤ 1 + 9 * k := by
  obtain ⟨hμ0, hμ1, -⟩ := fordMu_facts α hα
  intro k
  induction k with
  | zero =>
    have : ∀ ω, Xs α U 0 ω ^ 2 = (1 - fordMu α * 2) ^ 2 := by
      intro ω; simp [Xs, fordTreeAux, initTree, cherryCount]
    simp only [this, integral_const, smul_eq_mul, probReal_univ, one_mul]
    push_cast; nlinarith
  | succ k ih =>
    set H : PlaneTree ℕ → ℝ := fun y =>
      (((min (cherryCount y) (k + 3) : ℕ) : ℝ) - fordMu α * ((k : ℝ) + 3)) ^ 2 with hH
    have hHB : ∀ y, |H y| ≤ ((k : ℝ) + 3) ^ 2 := by
      intro y
      have h1 : ((min (cherryCount y) (k + 3) : ℕ) : ℝ) ≤ (k : ℝ) + 3 := by
        exact_mod_cast min_le_right _ _
      have h0 : (0 : ℝ) ≤ ((min (cherryCount y) (k + 3) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [abs_of_nonneg (sq_nonneg _)]
      apply sq_le_sq'
      · nlinarith
      · nlinarith
    have hstep := integral_step hU hunif α hα k H _ hHB
    have hL : ∀ ω, Xs α U (k + 1) ω ^ 2 = H (fordTreeAux α U (k + 1) ω) := by
      intro ω
      have hc : cherryCount (fordTreeAux α U (k + 1) ω) ≤ k + 3 := by
        have := cherryCount_le (fordTreeAux α U (k + 1) ω)
        rw [(nl_fordTreeAux α U (k + 1) ω).1] at this; omega
      simp only [Xs, hH, min_eq_left hc]; push_cast; ring_nf
    simp only [hL]
    rw [hstep]
    have hpt : ∀ ω, relSum α (k + 3) H (fordTreeAux α U k ω) /
        ((nl (fordTreeAux α U k ω) : ℝ) - α) ≤ Xs α U k ω ^ 2 + 9 := by
      intro ω
      obtain ⟨hn, ht⟩ := nl_fordTreeAux α U k ω
      set t := fordTreeAux α U k ω
      have hW := nl_pos_sub t ht α hα
      have hcongr : relSum α (k + 3) H t =
          relSum α (k + 3) (fun y => ((cherryCount y : ℝ) - fordMu α * (nl t + 1)) ^ 2) t := by
        apply relSum_congr
        intro q hq
        have hny := nl_attachRel (k + 3) t q hq
        have hc : cherryCount (attachRel t (k + 3) q) ≤ k + 3 := by
          have := cherryCount_le (attachRel t (k + 3) q); rw [hny, hn] at this; omega
        simp only [hH, min_eq_left hc, hn]; push_cast; ring_nf
      rw [hcongr, div_le_iff₀ hW]
      have hb := bound_X α hα (k + 3) t ht
      have hxs : Xs α U k ω = (cherryCount t : ℝ) - fordMu α * nl t := by
        change (cherryCount t : ℝ) - fordMu α * ((k : ℝ) + 2) =
          (cherryCount t : ℝ) - fordMu α * nl t
        rw [hn]; push_cast; ring
      rw [hxs]; linarith
    have hint1 : Integrable (fun ω => relSum α (k + 3) H (fordTreeAux α U k ω) /
        ((nl (fordTreeAux α U k ω) : ℝ) - α)) P :=
      integrable_tree hunif α k (fun t => relSum α (k + 3) H t / ((nl t : ℝ) - α)) _
        (fun ω => relSum_div_abs_le α hα (k + 3) _ (nl_fordTreeAux α U k ω).2 H _ hHB)
    have hXb : ∀ ω, |Xs α U k ω| ≤ 2 * ((k : ℝ) + 2) := by
      intro ω
      have h1 := cherryCount_le (fordTreeAux α U k ω)
      rw [(nl_fordTreeAux α U k ω).1] at h1
      have h1' : (cherryCount (fordTreeAux α U k ω) : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast h1
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      unfold Xs; rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ)
        (cherryCount (fordTreeAux α U k ω))]
    have hint2 : Integrable (fun ω => Xs α U k ω ^ 2) P := by
      have := integrable_tree hunif α k
        (fun t => ((cherryCount t : ℝ) - fordMu α * ((k : ℝ) + 2)) ^ 2) ((2 * ((k : ℝ) + 2)) ^ 2)
        (fun ω => by
          rw [abs_of_nonneg (sq_nonneg _)]
          have := hXb ω; unfold Xs at this
          exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2)
      exact this
    calc ∫ ω, relSum α (k + 3) H (fordTreeAux α U k ω) /
          ((nl (fordTreeAux α U k ω) : ℝ) - α) ∂P
        ≤ ∫ ω, (Xs α U k ω ^ 2 + 9) ∂P := integral_mono hint1 (hint2.add (integrable_const _)) hpt
      _ = ∫ ω, Xs α U k ω ^ 2 ∂P + 9 := by
          rw [integral_add hint2 (integrable_const _)]; simp
      _ ≤ 1 + 9 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith

private theorem Xs_sq_integrable (hunif : ∀ n, HasLaw (U n) volume P) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : Integrable (fun ω => Xs α U k ω ^ 2) P := by
  obtain ⟨hμ0, hμ1, -⟩ := fordMu_facts α hα
  refine integrable_tree hunif α k
    (fun t => ((cherryCount t : ℝ) - fordMu α * ((k : ℝ) + 2)) ^ 2) ((2 * ((k : ℝ) + 2)) ^ 2)
    (fun ω => ?_)
  have h1 := cherryCount_le (fordTreeAux α U k ω)
  rw [(nl_fordTreeAux α U k ω).1] at h1
  have h1' : (cherryCount (fordTreeAux α U k ω) : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast h1
  have h0 : (0 : ℝ) ≤ cherryCount (fordTreeAux α U k ω) := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_of_nonneg (sq_nonneg _)]
  apply sq_le_sq' <;> nlinarith

private theorem Zs_sq_integrable (hunif : ∀ n, HasLaw (U n) volume P) (α : ℝ) (k : ℕ) :
    Integrable (fun ω => Zs α U k ω ^ 2) P := by
  refine integrable_tree hunif α k
    (fun t => ((pitchforkCount t : ℝ) - (cherryCount t : ℝ) / 2) ^ 2) ((2 * ((k : ℝ) + 2)) ^ 2)
    (fun ω => ?_)
  have h1 := cherryCount_le (fordTreeAux α U k ω)
  have h2 := pitchforkCount_le (fordTreeAux α U k ω)
  rw [(nl_fordTreeAux α U k ω).1] at h1 h2
  have h1' : (cherryCount (fordTreeAux α U k ω) : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast h1
  have h2' : (pitchforkCount (fordTreeAux α U k ω) : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast h2
  have h0 : (0 : ℝ) ≤ cherryCount (fordTreeAux α U k ω) := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ pitchforkCount (fordTreeAux α U k ω) := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_of_nonneg (sq_nonneg _)]
  apply sq_le_sq' <;> nlinarith

private theorem moment_Z (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : ∀ k : ℕ, ∫ ω, Zs α U k ω ^ 2 ∂P ≤ 1 + 9 * k := by
  intro k
  induction k with
  | zero =>
    have : ∀ ω, Zs α U 0 ω ^ 2 = (0 - 1 / 2 : ℝ) ^ 2 := by
      intro ω; simp [Zs, fordTreeAux, initTree, cherryCount, pitchforkCount_node]
    simp only [this, integral_const, smul_eq_mul, probReal_univ, one_mul]
    norm_num
  | succ k ih =>
    set H : PlaneTree ℕ → ℝ := fun y =>
      (((min (pitchforkCount y) (k + 3) : ℕ) : ℝ) -
        ((min (cherryCount y) (k + 3) : ℕ) : ℝ) / 2) ^ 2 with hH
    have hHB : ∀ y, |H y| ≤ (2 * ((k : ℝ) + 3)) ^ 2 := by
      intro y
      have h1 : ((min (cherryCount y) (k + 3) : ℕ) : ℝ) ≤ (k : ℝ) + 3 := by
        exact_mod_cast min_le_right _ _
      have h2 : ((min (pitchforkCount y) (k + 3) : ℕ) : ℝ) ≤ (k : ℝ) + 3 := by
        exact_mod_cast min_le_right _ _
      have h0 : (0 : ℝ) ≤ ((min (cherryCount y) (k + 3) : ℕ) : ℝ) := Nat.cast_nonneg _
      have h0' : (0 : ℝ) ≤ ((min (pitchforkCount y) (k + 3) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [abs_of_nonneg (sq_nonneg _)]
      apply sq_le_sq' <;> nlinarith
    have hstep := integral_step hU hunif α hα k H _ hHB
    have hL : ∀ ω, Zs α U (k + 1) ω ^ 2 = H (fordTreeAux α U (k + 1) ω) := by
      intro ω
      have hn := (nl_fordTreeAux α U (k + 1) ω).1
      have hc : cherryCount (fordTreeAux α U (k + 1) ω) ≤ k + 3 := by
        have := cherryCount_le (fordTreeAux α U (k + 1) ω); omega
      have hp : pitchforkCount (fordTreeAux α U (k + 1) ω) ≤ k + 3 := by
        have := pitchforkCount_le (fordTreeAux α U (k + 1) ω); omega
      simp only [Zs, hH, min_eq_left hc, min_eq_left hp]
    simp only [hL]
    rw [hstep]
    have hpt : ∀ ω, relSum α (k + 3) H (fordTreeAux α U k ω) /
        ((nl (fordTreeAux α U k ω) : ℝ) - α) ≤
          Zs α U k ω ^ 2 + 9 / 4 + 3 / (4 * ((k : ℝ) + 1)) * Xs α U k ω ^ 2 := by
      intro ω
      obtain ⟨hn, ht⟩ := nl_fordTreeAux α U k ω
      set t := fordTreeAux α U k ω
      have hW := nl_pos_sub t ht α hα
      have hcongr : relSum α (k + 3) H t =
          relSum α (k + 3) (fun y => ((pitchforkCount y : ℝ) - (cherryCount y : ℝ) / 2) ^ 2) t := by
        apply relSum_congr
        intro q hq
        have hny := nl_attachRel (k + 3) t q hq
        have hc : cherryCount (attachRel t (k + 3) q) ≤ k + 3 := by
          have := cherryCount_le (attachRel t (k + 3) q); rw [hny, hn] at this; omega
        have hp : pitchforkCount (attachRel t (k + 3) q) ≤ k + 3 := by
          have := pitchforkCount_le (attachRel t (k + 3) q); rw [hny, hn] at this; omega
        simp only [hH, min_eq_left hc, min_eq_left hp]
      rw [hcongr]
      have hb := bound_Z α hα (k + 3) t
      have hxs : Xs α U k ω = (cherryCount t : ℝ) - fordMu α * nl t := by
        change (cherryCount t : ℝ) - fordMu α * ((k : ℝ) + 2) =
          (cherryCount t : ℝ) - fordMu α * nl t
        rw [hn]; push_cast; ring
      have hzs : Zs α U k ω = (pitchforkCount t : ℝ) - (cherryCount t : ℝ) / 2 := rfl
      rw [hxs, hzs]
      have hWk : (k : ℝ) + 1 ≤ (nl t : ℝ) - α := by
        rw [hn]; push_cast; linarith [hα.2]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hW]
      set x := (cherryCount t : ℝ) - fordMu α * nl t
      have hx2 := sq_nonneg x
      have hfrac : 3 / 4 * x ^ 2 ≤ 3 / (4 * ((k : ℝ) + 1)) * x ^ 2 * ((nl t : ℝ) - α) := by
        have hc : 0 ≤ 3 / (4 * ((k : ℝ) + 1)) * x ^ 2 := by positivity
        have h1 := mul_le_mul_of_nonneg_left hWk hc
        have he : 3 / (4 * ((k : ℝ) + 1)) * x ^ 2 * ((k : ℝ) + 1) = 3 / 4 * x ^ 2 := by
          field_simp
        linarith
      nlinarith
    have hint1 : Integrable (fun ω => relSum α (k + 3) H (fordTreeAux α U k ω) /
        ((nl (fordTreeAux α U k ω) : ℝ) - α)) P :=
      integrable_tree hunif α k (fun t => relSum α (k + 3) H t / ((nl t : ℝ) - α)) _
        (fun ω => relSum_div_abs_le α hα (k + 3) _ (nl_fordTreeAux α U k ω).2 H _ hHB)
    have hZi := Zs_sq_integrable hunif α (P := P) k
    have hXi := Xs_sq_integrable hunif α hα (P := P) k
    have hXm := moment_X hU hunif α hα k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc ∫ ω, relSum α (k + 3) H (fordTreeAux α U k ω) /
          ((nl (fordTreeAux α U k ω) : ℝ) - α) ∂P
        ≤ ∫ ω, (Zs α U k ω ^ 2 + 9 / 4 + 3 / (4 * ((k : ℝ) + 1)) * Xs α U k ω ^ 2) ∂P :=
          integral_mono hint1 ((hZi.add (integrable_const _)).add (hXi.const_mul _)) hpt
      _ = ∫ ω, Zs α U k ω ^ 2 ∂P + 9 / 4 + 3 / (4 * ((k : ℝ) + 1)) * ∫ ω, Xs α U k ω ^ 2 ∂P := by
          have i1 : Integrable (fun ω => Zs α U k ω ^ 2 + 9 / 4) P := hZi.add (integrable_const _)
          have i2 : Integrable (fun ω => 3 / (4 * ((k : ℝ) + 1)) * Xs α U k ω ^ 2) P :=
            hXi.const_mul _
          rw [integral_add i1 i2, integral_add hZi (integrable_const _), integral_const_mul]
          simp
      _ ≤ 1 + 9 * ((k + 1 : ℕ) : ℝ) := by
          have h1 : 3 / (4 * ((k : ℝ) + 1)) * ∫ ω, Xs α U k ω ^ 2 ∂P ≤
              3 / (4 * ((k : ℝ) + 1)) * (1 + 9 * k) :=
            mul_le_mul_of_nonneg_left hXm (by positivity)
          have h2 : 3 / (4 * ((k : ℝ) + 1)) * (1 + 9 * k) ≤ 27 / 4 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
          push_cast; linarith

private theorem pitchfork_cherry_ratio_main (hU : iIndepFun U P)
    (hunif : ∀ n, HasLaw (U n) volume P)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα1 : α < 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => (pitchforkCount (fordTree α U n ω) : ℝ) /
        (cherryCount (fordTree α U n ω) : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hX := ae_tendsto_div_of_second_moment (Xs α U) 1 10 zero_le_one (by norm_num)
    (Xs_sq_integrable hunif α hα)
    (fun k => by have := moment_X hU hunif α hα k; have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
                 linarith)
    (fun k ω => Xs_inc α hα k ω)
  have hZ := ae_tendsto_div_of_second_moment (Zs α U) (3 / 2) 10 (by norm_num) (by norm_num)
    (Zs_sq_integrable hunif α)
    (fun k => by have := moment_Z hU hunif α hα k; have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
                 linarith)
    (fun k ω => Zs_inc α k ω)
  filter_upwards [hX, hZ] with ω hx hz
  have hμpos : 0 < fordMu α := div_pos (by linarith) (by linarith)
  have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hC : Tendsto (fun k : ℕ => (cherryCount (fordTreeAux α U k ω) : ℝ) / ((k : ℝ) + 1))
      atTop (𝓝 (fordMu α)) := by
    have h := (hx.add (tendsto_const_nhds (x := fordMu α))).add (hinv.const_mul (fordMu α))
    rw [zero_add, mul_zero, add_zero] at h
    refine h.congr (fun k => ?_)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [Xs]; field_simp; ring
  have hA : Tendsto (fun k : ℕ => (pitchforkCount (fordTreeAux α U k ω) : ℝ) / ((k : ℝ) + 1))
      atTop (𝓝 (fordMu α / 2)) := by
    have h := hz.add (hC.div_const 2)
    rw [zero_add] at h
    refine h.congr (fun k => ?_)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [Zs]; field_simp; ring
  have hR := hA.div hC (ne_of_gt hμpos)
  rw [show fordMu α / 2 / fordMu α = 1 / 2 by field_simp] at hR
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  refine hR.congr (fun k => ?_)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hk1]
  rfl

end Prob

end Domains.Biology.Phylogenetics.FordAlphaPitchforkCherryRatio

namespace WantedExt.Biology.FordAlphaCherryPitchforkWanted

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.Phylogenetics.FordAlphaModel

/-- **Ratio of pitchforks to cherries under Ford's alpha model.** For `0 ≤ α < 1`,
with `Aₙ` and `Cₙ` the pitchfork and cherry counts of the Ford tree `Tₙ` built from
i.i.d. uniform noise, `Aₙ / Cₙ → 1 / 2` almost surely.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (i). -/
public theorem ford_alpha_pitchfork_cherry_ratio {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → unitInterval)
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (α < 1 →
      ∀ᵐ ω ∂P, Tendsto
        (fun n : ℕ => (pitchforkCount (fordTree α U n ω) : ℝ) /
          (cherryCount (fordTree α U n ω) : ℝ))
        atTop (𝓝 (1 / 2 : ℝ))) :=
  fun hα1 => Domains.Biology.Phylogenetics.FordAlphaPitchforkCherryRatio.pitchfork_cherry_ratio_main
    hU hunif α hα hα1

end WantedExt.Biology.FordAlphaCherryPitchforkWanted
