/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.JukesCantor
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Monotypic alignments make every Jukes–Cantor topology optimal

For a monotypic alignment (every site shows a single nucleotide among its
non-gap entries, and no site is entirely gapped), every rooted binary topology
in which each taxon labels exactly one leaf has optimized Jukes–Cantor
likelihood `(1/4)^R`, and so it is maximum-likelihood optimal among all such
topologies.
The upper bound pushes each site likelihood down to the uniform stationary
distribution; the lower bound drives all edge substitution probabilities to
zero, where each site likelihood tends to the uniform root weight.

Source: T. Warnow, "Standard maximum likelihood analyses of alignments with gaps can be
statistically inconsistent", PLoS Currents: Tree of Life (2012), Lemma 1 and Theorem 1,
https://doi.org/10.1371/currents.RRN1308.
-/

@[expose] public section

namespace WantedExt.Biology.MonotypicAlignmentWanted

open MathlibExt.Biology.Phylogenetics.JukesCantor

/-- A rooted binary topology with taxa at its leaves. -/
inductive Topology (S : Type*) where
  | leaf : S → Topology S
  | node : Topology S → Topology S → Topology S

/-- Leaf labels, retaining multiplicities. -/
def leafLabels {S : Type*} : Topology S → Multiset S
  | .leaf s => {s}
  | .node l r => leafLabels l + leafLabels r

/-- Every taxon labels exactly one leaf. -/
def WellFormed {S : Type*} [Fintype S] (T : Topology S) : Prop :=
  leafLabels T = (Finset.univ : Finset S).val

/-- The open range of total substitution probabilities on an edge. -/
abbrev EdgeProbability := {p : ℝ // 0 < p ∧ p < 3 / 4}

/-- Edge parameters, with one substitution probability for each child edge. -/
def Parameters {S : Type*} : Topology S → Type
  | .leaf _ => PUnit
  | .node l r => (EdgeProbability × Parameters l) × (EdgeProbability × Parameters r)

/-- Parameterizing the existing JC kernel by total substitution probability gives probability
`1 - p` of no change and probability `p / 3` of each other nucleotide. -/
theorem jcProb_jcDistance (p : EdgeProbability) (a b : Fin 4) :
    jcProb 1 (jcDistance p) a b = if a = b then 1 - (p : ℝ) else (p : ℝ) / 3 := by
  have hp : 0 < 1 - 4 / 3 * (p : ℝ) := by linarith [p.property.2]
  have he : Real.exp (-4 * 1 * jcDistance (p : ℝ) / 3) = 1 - 4 / 3 * (p : ℝ) := by
    simp only [jcDistance]
    rw [show -4 * 1 * (-(3 / 4) * Real.log (1 - 4 / 3 * (p : ℝ))) / 3 =
      Real.log (1 - 4 / 3 * (p : ℝ)) by ring, Real.exp_log hp]
  simp only [jcProb, he]
  split_ifs <;> ring

/-- Conditional site likelihood. A gap contributes weight one for every state, so the sums
over child states marginalize missing nucleotides as well as internal states. -/
noncomputable def partialLikelihood {S : Type*} (obs : S → Option (Fin 4)) :
    (T : Topology S) → Parameters T → Fin 4 → ℝ
  | .leaf s, _, a =>
      match obs s with
      | none => 1
      | some b => if a = b then 1 else 0
  | .node l r, θ, a =>
      (∑ b : Fin 4, jcProb 1 (jcDistance θ.1.1) a b * partialLikelihood obs l θ.1.2 b) *
        (∑ b : Fin 4, jcProb 1 (jcDistance θ.2.1) a b * partialLikelihood obs r θ.2.2 b)

/-- Alignment likelihood with uniform root states and independent sites sharing the same
edge parameters. `none` denotes a gap. -/
noncomputable def likelihood {S : Type*} {R : ℕ} (A : Fin R → S → Option (Fin 4))
    (T : Topology S) (θ : Parameters T) : ℝ :=
  ∏ i, ∑ a : Fin 4, (1 / 4 : ℝ) * partialLikelihood (A i) T θ a

/-- The supremum over the open JC parameter space; attainment is not required. -/
noncomputable def mlLikelihood {S : Type*} {R : ℕ} (A : Fin R → S → Option (Fin 4))
    (T : Topology S) : ℝ :=
  sSup (Set.range (likelihood A T))

/-- Every site has an observed nucleotide, and all its observed nucleotides agree. -/
def Monotypic {S : Type*} {R : ℕ} (A : Fin R → S → Option (Fin 4)) : Prop :=
  ∀ i, ∃ a : Fin 4, (∃ s, A i s = some a) ∧ ∀ s, A i s = none ∨ A i s = some a

/-- A subtree contains an observed (non-gap) taxon. -/
private def HasObs {S : Type*} (obs : S → Option (Fin 4)) : Topology S → Prop
  | .leaf s => (obs s).isSome
  | .node l r => HasObs obs l ∨ HasObs obs r

/-- The Jukes–Cantor distance of an edge probability is nonnegative. -/
private theorem jcDistance_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 3 / 4) :
    0 ≤ jcDistance p := by
  have hpos : 0 < 1 - 4 / 3 * p := by linarith
  have hlt1 : 1 - 4 / 3 * p < 1 := by linarith
  have hlog : Real.log (1 - 4 / 3 * p) < 0 := Real.log_neg hpos hlt1
  simp only [jcDistance]
  linarith

/-- Transition probabilities on an edge are nonnegative. -/
private theorem jcProb_edge_nonneg (p : EdgeProbability) (a b : Fin 4) :
    0 ≤ jcProb 1 (jcDistance p) a b := by
  have h : 0 ≤ 1 * jcDistance (p : ℝ) := by
    rw [one_mul]
    exact jcDistance_nonneg p.property.1 p.property.2
  exact jcProb_nonneg h a b

/-- The Jukes–Cantor transition matrix is symmetric. -/
private theorem jcProb_symm (t : ℝ) (a b : Fin 4) : jcProb 1 t a b = jcProb 1 t b a := by
  simp only [jcProb]
  by_cases h : a = b
  · simp only [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- Column sums of the edge transition matrix equal one. -/
private theorem sum_jcProb_col (t : ℝ) (b : Fin 4) : ∑ a, jcProb 1 t a b = 1 := by
  have h : ∑ a, jcProb 1 t a b = ∑ a, jcProb 1 t b a :=
    Finset.sum_congr rfl fun a _ => jcProb_symm t a b
  rw [h]
  exact sum_jcProb 1 t b

/-- Pushing a message through an edge preserves its uniform average (stationarity). -/
private theorem transport_stationary (t : ℝ) {m : Fin 4 → ℝ} :
    ∑ a, (1 / 4 : ℝ) * ∑ b, jcProb 1 t a b * m b = ∑ b, (1 / 4 : ℝ) * m b := by
  calc ∑ a, (1 / 4 : ℝ) * ∑ b, jcProb 1 t a b * m b
      = ∑ a, ∑ b, (1 / 4 : ℝ) * (jcProb 1 t a b * m b) := by simp_rw [Finset.mul_sum]
    _ = ∑ b, ∑ a, (1 / 4 : ℝ) * (jcProb 1 t a b * m b) := Finset.sum_comm
    _ = ∑ b, (1 / 4 : ℝ) * m b := by
        apply Finset.sum_congr rfl
        intro b _
        have hfactor : ∑ a, (1 / 4 : ℝ) * (jcProb 1 t a b * m b)
            = (∑ a, (1 / 4 : ℝ) * jcProb 1 t a b) * m b := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          ring
        rw [hfactor, ← Finset.mul_sum, sum_jcProb_col t b, mul_one]

/-- Messages pushed through an edge stay nonnegative. -/
private theorem transport_nonneg (p : EdgeProbability) (a : Fin 4) {m : Fin 4 → ℝ}
    (hm : ∀ b, 0 ≤ m b) : 0 ≤ ∑ b, jcProb 1 (jcDistance p) a b * m b := by
  apply Finset.sum_nonneg
  intro b _
  exact mul_nonneg (jcProb_edge_nonneg p a b) (hm b)

/-- Messages pushed through an edge stay below one. -/
private theorem transport_le_one (p : EdgeProbability) (a : Fin 4) {m : Fin 4 → ℝ}
    (hm1 : ∀ b, m b ≤ 1) :
    ∑ b, jcProb 1 (jcDistance p) a b * m b ≤ 1 := by
  calc ∑ b, jcProb 1 (jcDistance p) a b * m b
      ≤ ∑ b, jcProb 1 (jcDistance p) a b * 1 := by
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left (hm1 b) (jcProb_edge_nonneg p a b)
    _ = ∑ b, jcProb 1 (jcDistance p) a b := by simp only [mul_one]
    _ = 1 := sum_jcProb 1 _ a

/-- Conditional likelihoods are nonnegative. -/
private theorem pl_nonneg {S : Type*} (obs : S → Option (Fin 4)) :
    ∀ (T : Topology S) (θ : Parameters T) (a : Fin 4),
      0 ≤ partialLikelihood obs T θ a := by
  intro T
  induction T with
  | leaf s =>
      intro θ a
      cases h : obs s
      · simp only [partialLikelihood, h]
        norm_num
      · simp only [partialLikelihood, h]
        split_ifs <;> norm_num
  | node l r ihl ihr =>
      intro θ a
      simp only [partialLikelihood]
      apply mul_nonneg
      · exact transport_nonneg θ.1.1 a (ihl θ.1.2)
      · exact transport_nonneg θ.2.1 a (ihr θ.2.2)

/-- Conditional likelihoods are at most one. -/
private theorem pl_le_one {S : Type*} (obs : S → Option (Fin 4)) :
    ∀ (T : Topology S) (θ : Parameters T) (a : Fin 4),
      partialLikelihood obs T θ a ≤ 1 := by
  intro T
  induction T with
  | leaf s =>
      intro θ a
      cases h : obs s
      · simp only [partialLikelihood, h]
        norm_num
      · simp only [partialLikelihood, h]
        split_ifs <;> norm_num
  | node l r ihl ihr =>
      intro θ a
      simp only [partialLikelihood]
      have hL0 := transport_nonneg θ.1.1 a (pl_nonneg obs l θ.1.2)
      have hL1 := transport_le_one θ.1.1 a (ihl θ.1.2)
      have hR0 := transport_nonneg θ.2.1 a (pl_nonneg obs r θ.2.2)
      have hR1 := transport_le_one θ.2.1 a (ihr θ.2.2)
      calc (∑ b, jcProb 1 (jcDistance θ.1.1) a b * partialLikelihood obs l θ.1.2 b) *
            (∑ b, jcProb 1 (jcDistance θ.2.1) a b * partialLikelihood obs r θ.2.2 b)
          ≤ 1 * (∑ b, jcProb 1 (jcDistance θ.2.1) a b * partialLikelihood obs r θ.2.2 b) :=
            mul_le_mul_of_nonneg_right hL1 hR0
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hR1 zero_le_one
        _ = 1 := one_mul 1

/-- Gap-only subtrees contribute likelihood one in every state. -/
private theorem gap_all {S : Type*} (obs : S → Option (Fin 4)) :
    ∀ (U : Topology S) (θ : Parameters U), ¬HasObs obs U →
      ∀ a, partialLikelihood obs U θ a = 1 := by
  intro U
  induction U with
  | leaf s =>
      intro θ h a
      have hnone : obs s = none := by
        simp only [HasObs] at h
        cases hobs : obs s <;> simp_all
      simp only [partialLikelihood, hnone]
  | node l r ihl ihr =>
      intro θ h a
      simp only [partialLikelihood]
      simp only [HasObs] at h
      have hnl : ¬HasObs obs l := fun hl => h (Or.inl hl)
      have hnr : ¬HasObs obs r := fun hr => h (Or.inr hr)
      have hL : (∑ b, jcProb 1 (jcDistance θ.1.1) a b * partialLikelihood obs l θ.1.2 b) = 1 := by
        have hm : ∀ b, partialLikelihood obs l θ.1.2 b = 1 := ihl θ.1.2 hnl
        simp_rw [hm]
        simp only [mul_one]
        exact sum_jcProb 1 _ a
      have hR : (∑ b, jcProb 1 (jcDistance θ.2.1) a b * partialLikelihood obs r θ.2.2 b) = 1 := by
        have hm : ∀ b, partialLikelihood obs r θ.2.2 b = 1 := ihr θ.2.2 hnr
        simp_rw [hm]
        simp only [mul_one]
        exact sum_jcProb 1 _ a
      rw [hL, hR, mul_one]

open scoped Classical in
/-- A site with an observed taxon has likelihood at most the uniform root weight. -/
private theorem site_bound {S : Type*} (obs : S → Option (Fin 4)) :
    ∀ (U : Topology S) (θ : Parameters U), HasObs obs U →
      ∑ a, (1 / 4 : ℝ) * partialLikelihood obs U θ a ≤ 1 / 4 := by
  intro U
  induction U with
  | leaf s =>
      intro θ hobs
      simp only [HasObs] at hobs
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hobs
      have hPL : ∀ a, partialLikelihood obs (.leaf s) θ a = (if a = b then (1 : ℝ) else 0) := by
        intro a
        simp only [partialLikelihood, hb]
      simp_rw [hPL]
      have h0 : ∀ a ∈ (Finset.univ : Finset (Fin 4)),
          a ≠ b → (1 / 4 : ℝ) * (if a = b then (1 : ℝ) else 0) = 0 := by
        intro a _ hab
        simp [hab]
      have h1 : b ∉ Finset.univ → (1 / 4 : ℝ) * (if b = b then (1 : ℝ) else 0) = 0 := by
        intro hbmem
        exact absurd (Finset.mem_univ b) hbmem
      rw [Finset.sum_eq_single b h0 h1]
      simp
  | node l r ihl ihr =>
      intro θ hobs
      simp only [partialLikelihood]
      by_cases hl : HasObs obs l <;> by_cases hr : HasObs obs r
      · have hL0 : ∀ a, 0 ≤ ∑ b, jcProb 1 (jcDistance θ.1.1) a b *
            partialLikelihood obs l θ.1.2 b :=
          fun a => transport_nonneg θ.1.1 a (pl_nonneg obs l θ.1.2)
        have hR1 : ∀ a, ∑ b, jcProb 1 (jcDistance θ.2.1) a b *
            partialLikelihood obs r θ.2.2 b ≤ 1 :=
          fun a => transport_le_one θ.2.1 a (pl_le_one obs r θ.2.2)
        calc ∑ a, (1 / 4 : ℝ) * ((∑ b, jcProb 1 (jcDistance θ.1.1) a b *
              partialLikelihood obs l θ.1.2 b) *
              (∑ b, jcProb 1 (jcDistance θ.2.1) a b * partialLikelihood obs r θ.2.2 b))
            ≤ ∑ a, (1 / 4 : ℝ) * (∑ b, jcProb 1 (jcDistance θ.1.1) a b *
              partialLikelihood obs l θ.1.2 b) := by
              apply Finset.sum_le_sum
              intro a _
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              calc (∑ b, jcProb 1 (jcDistance θ.1.1) a b * partialLikelihood obs l θ.1.2 b) *
                    (∑ b, jcProb 1 (jcDistance θ.2.1) a b * partialLikelihood obs r θ.2.2 b)
                  ≤ (∑ b, jcProb 1 (jcDistance θ.1.1) a b * partialLikelihood obs l θ.1.2 b) * 1 :=
                    mul_le_mul_of_nonneg_left (hR1 a) (hL0 a)
                _ = (∑ b, jcProb 1 (jcDistance θ.1.1) a b *
                  partialLikelihood obs l θ.1.2 b) := mul_one _
          _ = ∑ b, (1 / 4 : ℝ) * partialLikelihood obs l θ.1.2 b := transport_stationary _
          _ ≤ 1 / 4 := ihl θ.1.2 hl
      · have hR1' : ∀ a, (∑ b, jcProb 1 (jcDistance θ.2.1) a b *
            partialLikelihood obs r θ.2.2 b) = 1 := by
          intro a
          have hm : ∀ b, partialLikelihood obs r θ.2.2 b = 1 := gap_all obs r θ.2.2 hr
          simp_rw [hm]
          simp only [mul_one]
          exact sum_jcProb 1 _ a
        calc ∑ a, (1 / 4 : ℝ) * ((∑ b, jcProb 1 (jcDistance θ.1.1) a b *
              partialLikelihood obs l θ.1.2 b) *
              (∑ b, jcProb 1 (jcDistance θ.2.1) a b * partialLikelihood obs r θ.2.2 b))
            = ∑ a, (1 / 4 : ℝ) * (∑ b, jcProb 1 (jcDistance θ.1.1) a b *
              partialLikelihood obs l θ.1.2 b) := by
              apply Finset.sum_congr rfl
              intro a _
              rw [hR1' a, mul_one]
          _ = ∑ b, (1 / 4 : ℝ) * partialLikelihood obs l θ.1.2 b := transport_stationary _
          _ ≤ 1 / 4 := ihl θ.1.2 hl
      · have hL1' : ∀ a, (∑ b, jcProb 1 (jcDistance θ.1.1) a b *
            partialLikelihood obs l θ.1.2 b) = 1 := by
          intro a
          have hm : ∀ b, partialLikelihood obs l θ.1.2 b = 1 := gap_all obs l θ.1.2 hl
          simp_rw [hm]
          simp only [mul_one]
          exact sum_jcProb 1 _ a
        calc ∑ a, (1 / 4 : ℝ) * ((∑ b, jcProb 1 (jcDistance θ.1.1) a b *
              partialLikelihood obs l θ.1.2 b) *
              (∑ b, jcProb 1 (jcDistance θ.2.1) a b * partialLikelihood obs r θ.2.2 b))
            = ∑ a, (1 / 4 : ℝ) * (∑ b, jcProb 1 (jcDistance θ.2.1) a b *
              partialLikelihood obs r θ.2.2 b) := by
              apply Finset.sum_congr rfl
              intro a _
              rw [hL1' a, one_mul]
          _ = ∑ b, (1 / 4 : ℝ) * partialLikelihood obs r θ.2.2 b := transport_stationary _
          _ ≤ 1 / 4 := ihr θ.2.2 hr
      · simp only [HasObs] at hobs
        rcases hobs with h | h
        · exact absurd h hl
        · exact absurd h hr

/-- An observed taxon at a leaf witnesses an observation in the whole tree. -/
private theorem hasObs_of_mem {S : Type*} (obs : S → Option (Fin 4)) (b : Fin 4) :
    ∀ (T : Topology S) (s : S), obs s = some b → s ∈ leafLabels T → HasObs obs T := by
  intro T
  induction T with
  | leaf s' =>
      intro s hs hmem
      simp only [leafLabels, Multiset.mem_singleton] at hmem
      subst hmem
      simp [HasObs, hs]
  | node l r ihl ihr =>
      intro s hs hmem
      simp only [leafLabels, Multiset.mem_add] at hmem
      simp only [HasObs]
      rcases hmem with h | h
      · exact Or.inl (ihl s hs h)
      · exact Or.inr (ihr s hs h)

/-- Product of stay probabilities over all edges. -/
private def edgeProd {S : Type*} : (T : Topology S) → Parameters T → ℝ
  | .leaf _, _ => 1
  | .node l r, θ => (1 - (θ.1.1 : ℝ)) * (1 - (θ.2.1 : ℝ)) * edgeProd l θ.1.2 * edgeProd r θ.2.2

/-- The stay-product is nonnegative. -/
private theorem edgeProd_nonneg {S : Type*} :
    ∀ (T : Topology S) (θ : Parameters T), 0 ≤ edgeProd T θ := by
  intro T
  induction T with
  | leaf s =>
      intro θ
      simp only [edgeProd]
      norm_num
  | node l r ihl ihr =>
      intro θ
      simp only [edgeProd]
      have hp1 : (0 : ℝ) ≤ 1 - (θ.1.1 : ℝ) := by linarith [θ.1.1.property.2]
      have hp2 : (0 : ℝ) ≤ 1 - (θ.2.1 : ℝ) := by linarith [θ.2.1.property.2]
      exact mul_nonneg (mul_nonneg (mul_nonneg hp1 hp2) (ihl θ.1.2)) (ihr θ.2.2)

/-- At the consensus state, the conditional likelihood is at least the stay-product. -/
private theorem pl_lower {S : Type*} (obs : S → Option (Fin 4)) (c : Fin 4)
    (hcon : ∀ s, obs s = none ∨ obs s = some c) :
    ∀ (T : Topology S) (θ : Parameters T), edgeProd T θ ≤ partialLikelihood obs T θ c := by
  intro T
  induction T with
  | leaf s =>
      intro θ
      rcases hcon s with h | h
      · simp only [edgeProd, partialLikelihood, h]
        norm_num
      · simp [edgeProd, partialLikelihood, h]
  | node l r ihl ihr =>
      intro θ
      simp only [partialLikelihood, edgeProd]
      have hstay1 : jcProb 1 (jcDistance θ.1.1) c c = 1 - (θ.1.1 : ℝ) := by
        rw [jcProb_jcDistance θ.1.1 c c, if_pos rfl]
      have hstay2 : jcProb 1 (jcDistance θ.2.1) c c = 1 - (θ.2.1 : ℝ) := by
        rw [jcProb_jcDistance θ.2.1 c c, if_pos rfl]
      have hL : (1 - (θ.1.1 : ℝ)) * edgeProd l θ.1.2
          ≤ ∑ b, jcProb 1 (jcDistance θ.1.1) c b * partialLikelihood obs l θ.1.2 b := by
        have hnn : ∀ b ∈ (Finset.univ : Finset (Fin 4)),
            0 ≤ jcProb 1 (jcDistance θ.1.1) c b * partialLikelihood obs l θ.1.2 b := by
          intro b _
          exact mul_nonneg (jcProb_edge_nonneg θ.1.1 c b) (pl_nonneg obs l θ.1.2 b)
        have hsingle : jcProb 1 (jcDistance θ.1.1) c c * partialLikelihood obs l θ.1.2 c
            ≤ ∑ b, jcProb 1 (jcDistance θ.1.1) c b * partialLikelihood obs l θ.1.2 b :=
          Finset.single_le_sum hnn (Finset.mem_univ c)
        rw [hstay1] at hsingle
        calc (1 - (θ.1.1 : ℝ)) * edgeProd l θ.1.2
            ≤ (1 - (θ.1.1 : ℝ)) * partialLikelihood obs l θ.1.2 c :=
              mul_le_mul_of_nonneg_left (ihl θ.1.2) (by linarith [θ.1.1.property.2])
          _ ≤ ∑ b, jcProb 1 (jcDistance θ.1.1) c b * partialLikelihood obs l θ.1.2 b := hsingle
      have hR : (1 - (θ.2.1 : ℝ)) * edgeProd r θ.2.2
          ≤ ∑ b, jcProb 1 (jcDistance θ.2.1) c b * partialLikelihood obs r θ.2.2 b := by
        have hnn : ∀ b ∈ (Finset.univ : Finset (Fin 4)),
            0 ≤ jcProb 1 (jcDistance θ.2.1) c b * partialLikelihood obs r θ.2.2 b := by
          intro b _
          exact mul_nonneg (jcProb_edge_nonneg θ.2.1 c b) (pl_nonneg obs r θ.2.2 b)
        have hsingle : jcProb 1 (jcDistance θ.2.1) c c * partialLikelihood obs r θ.2.2 c
            ≤ ∑ b, jcProb 1 (jcDistance θ.2.1) c b * partialLikelihood obs r θ.2.2 b :=
          Finset.single_le_sum hnn (Finset.mem_univ c)
        rw [hstay2] at hsingle
        calc (1 - (θ.2.1 : ℝ)) * edgeProd r θ.2.2
            ≤ (1 - (θ.2.1 : ℝ)) * partialLikelihood obs r θ.2.2 c :=
              mul_le_mul_of_nonneg_left (ihr θ.2.2) (by linarith [θ.2.1.property.2])
          _ ≤ ∑ b, jcProb 1 (jcDistance θ.2.1) c b * partialLikelihood obs r θ.2.2 b := hsingle
      have hE1 : 0 ≤ (1 - (θ.1.1 : ℝ)) * edgeProd l θ.1.2 :=
        mul_nonneg (by linarith [θ.1.1.property.2]) (edgeProd_nonneg l θ.1.2)
      have hE2 : 0 ≤ (1 - (θ.2.1 : ℝ)) * edgeProd r θ.2.2 :=
        mul_nonneg (by linarith [θ.2.1.property.2]) (edgeProd_nonneg r θ.2.2)
      calc (1 - (θ.1.1 : ℝ)) * (1 - (θ.2.1 : ℝ)) * edgeProd l θ.1.2 * edgeProd r θ.2.2
          = ((1 - (θ.1.1 : ℝ)) * edgeProd l θ.1.2) *
            ((1 - (θ.2.1 : ℝ)) * edgeProd r θ.2.2) := by ring
        _ ≤ (∑ b, jcProb 1 (jcDistance θ.1.1) c b * partialLikelihood obs l θ.1.2 b) *
            (∑ b, jcProb 1 (jcDistance θ.2.1) c b * partialLikelihood obs r θ.2.2 b) :=
            mul_le_mul hL hR hE2 (hE1.trans hL)

/-- The number of edges of a topology. -/
private def numEdges {S : Type*} : Topology S → ℕ
  | .leaf _ => 0
  | .node l r => numEdges l + numEdges r + 2

/-- Parameters assigning every edge the same substitution probability. -/
private def constParams {S : Type*} (δ : EdgeProbability) : (T : Topology S) → Parameters T
  | .leaf _ => PUnit.unit
  | .node l r => ((δ, constParams δ l), (δ, constParams δ r))

/-- The stay-product of constant parameters is a power. -/
private theorem edgeProd_const {S : Type*} (δ : EdgeProbability) :
    ∀ (T : Topology S), edgeProd T (constParams δ T) = (1 - (δ : ℝ)) ^ numEdges T := by
  intro T
  induction T with
  | leaf s =>
      simp only [edgeProd, numEdges, pow_zero]
  | node l r ihl ihr =>
      simp only [edgeProd, constParams, numEdges]
      rw [ihl, ihr, pow_add, pow_add]
      ring

/-- Bernoulli's inequality for stay probabilities. -/
private theorem bernoulli_stay (δ : ℝ) (hδ : δ ≤ 2) (n : ℕ) :
    1 - n * δ ≤ (1 - δ) ^ n := by
  have h := one_add_mul_le_pow (a := -δ) (by linarith) n
  simpa [sub_eq_add_neg] using h

/-- Each site likelihood is at least the uniform weight times the stay-product. -/
private theorem siteLB {S : Type*} {R : ℕ} (A : Fin R → S → Option (Fin 4))
    (hA : Monotypic A) (T : Topology S) (θ : Parameters T) (i : Fin R) :
    (1 / 4 : ℝ) * edgeProd T θ ≤ ∑ a, (1 / 4 : ℝ) * partialLikelihood (A i) T θ a := by
  obtain ⟨c, _, hcon⟩ := hA i
  have hnn : ∀ a ∈ (Finset.univ : Finset (Fin 4)),
      0 ≤ (1 / 4 : ℝ) * partialLikelihood (A i) T θ a := by
    intro a _
    exact mul_nonneg (by norm_num) (pl_nonneg (A i) T θ a)
  have hsingle : (1 / 4 : ℝ) * partialLikelihood (A i) T θ c
      ≤ ∑ a, (1 / 4 : ℝ) * partialLikelihood (A i) T θ a :=
    Finset.single_le_sum hnn (Finset.mem_univ c)
  calc (1 / 4 : ℝ) * edgeProd T θ
      ≤ (1 / 4 : ℝ) * partialLikelihood (A i) T θ c :=
        mul_le_mul_of_nonneg_left (pl_lower (A i) c hcon T θ) (by norm_num)
    _ ≤ ∑ a, (1 / 4 : ℝ) * partialLikelihood (A i) T θ a := hsingle

/-- The alignment likelihood is at least the per-site lower bounds multiplied. -/
private theorem likelihoodLB {S : Type*} {R : ℕ} (A : Fin R → S → Option (Fin 4))
    (hA : Monotypic A) (T : Topology S) (θ : Parameters T) :
    ((1 / 4 : ℝ) * edgeProd T θ) ^ R ≤ likelihood A T θ := by
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin R)), 0 ≤ (1 / 4 : ℝ) * edgeProd T θ := by
    intro i _
    exact mul_nonneg (by norm_num) (edgeProd_nonneg T θ)
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin R)),
      (1 / 4 : ℝ) * edgeProd T θ ≤ ∑ a, (1 / 4 : ℝ) * partialLikelihood (A i) T θ a := by
    intro i _
    exact siteLB A hA T θ i
  have hprod := Finset.prod_le_prod₀ hnn hle
  simp only [likelihood, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod ⊢
  exact hprod

/-- With all edges at `δ`, the likelihood is close to `(1/4)^R` by Bernoulli. -/
private theorem likelihood_lower {S : Type*} {R : ℕ} (A : Fin R → S → Option (Fin 4))
    (hA : Monotypic A) (T : Topology S) (δ : EdgeProbability) :
    (1 / 4 : ℝ) ^ R * (1 - (numEdges T * R : ℕ) * (δ : ℝ))
      ≤ likelihood A T (constParams δ T) := by
  have hbern := bernoulli_stay (δ : ℝ) (by linarith [δ.property.2]) (numEdges T * R)
  have hbase := likelihoodLB A hA T (constParams δ T)
  rw [edgeProd_const δ T] at hbase
  have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ R := by positivity
  calc (1 / 4 : ℝ) ^ R * (1 - (numEdges T * R : ℕ) * (δ : ℝ))
      ≤ (1 / 4 : ℝ) ^ R * (1 - (δ : ℝ)) ^ (numEdges T * R) :=
        mul_le_mul_of_nonneg_left hbern hpow
    _ = ((1 / 4 : ℝ) * (1 - (δ : ℝ)) ^ numEdges T) ^ R := by simp only [mul_pow, pow_mul]
    _ ≤ likelihood A T (constParams δ T) := hbase

/-- A valid edge probability. -/
private noncomputable def halfProb : EdgeProbability := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Every parameter choice yields likelihood at most `(1/4)^R`. -/
private theorem likelihood_upper {S : Type*} [Fintype S] {R : ℕ}
    (A : Fin R → S → Option (Fin 4)) (hA : Monotypic A) (T : Topology S)
    (hT : WellFormed T) (θ : Parameters T) : likelihood A T θ ≤ (1 / 4 : ℝ) ^ R := by
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin R)),
      0 ≤ ∑ a, (1 / 4 : ℝ) * partialLikelihood (A i) T θ a := by
    intro i _
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (by norm_num) (pl_nonneg (A i) T θ a)
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin R)),
      (∑ a, (1 / 4 : ℝ) * partialLikelihood (A i) T θ a) ≤ 1 / 4 := by
    intro i _
    obtain ⟨c, ⟨s, hs⟩, _⟩ := hA i
    have hmem : s ∈ leafLabels T := by
      rw [hT, Finset.mem_val]
      exact Finset.mem_univ s
    exact site_bound (A i) T θ (hasObs_of_mem (A i) c T s hs hmem)
  have hprod := Finset.prod_le_prod₀ hnn hle
  simp only [likelihood, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod ⊢
  exact hprod

/-- Likelihoods reach within any positive tolerance of `(1/4)^R`. -/
private theorem exists_close' {S : Type*} {R : ℕ} (A : Fin R → S → Option (Fin 4))
    (hA : Monotypic A) (T : Topology S) (ε : ℝ) (hε : 0 < ε) :
    ∃ θ, (1 / 4 : ℝ) ^ R - ε ≤ likelihood A T θ := by
  by_cases hn : numEdges T * R = 0
  · refine ⟨constParams halfProb T, ?_⟩
    have hlb := likelihood_lower A hA T halfProb
    rw [hn] at hlb
    simp only [Nat.cast_zero, zero_mul, sub_zero, mul_one] at hlb
    linarith
  · have hnpos : 0 < numEdges T * R := Nat.pos_of_ne_zero hn
    have hCpos : 0 < (1 / 4 : ℝ) ^ R * (numEdges T * R : ℕ) :=
      mul_pos (by positivity) (by exact_mod_cast hnpos)
    have hδ0 : 0 < min (1 / 2 : ℝ) (ε / ((1 / 4 : ℝ) ^ R * (numEdges T * R : ℕ))) :=
      lt_min (by norm_num) (div_pos hε hCpos)
    have hδ1 : min (1 / 2 : ℝ) (ε / ((1 / 4 : ℝ) ^ R * (numEdges T * R : ℕ))) < 3 / 4 :=
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set δ : EdgeProbability :=
      ⟨min (1 / 2 : ℝ) (ε / ((1 / 4 : ℝ) ^ R * (numEdges T * R : ℕ))), hδ0, hδ1⟩ with hδ
    refine ⟨constParams δ T, ?_⟩
    have hlb := likelihood_lower A hA T δ
    have hδle : (δ : ℝ) ≤ ε / ((1 / 4 : ℝ) ^ R * (numEdges T * R : ℕ)) := min_le_right _ _
    have h1 : (δ : ℝ) * ((1 / 4 : ℝ) ^ R * (numEdges T * R : ℕ)) ≤ ε :=
      (le_div_iff₀ hCpos).mp hδle
    linarith [hlb, h1]

/-- Likelihoods approach `(1/4)^R` arbitrarily closely. -/
private theorem exists_close {S : Type*} {R : ℕ} (A : Fin R → S → Option (Fin 4))
    (hA : Monotypic A) (T : Topology S) (ε : ℝ) (hε : 0 < ε) :
    ∃ θ, (1 / 4 : ℝ) ^ R - ε < likelihood A T θ := by
  obtain ⟨θ, hθ⟩ := exists_close' A hA T (ε / 2) (half_pos hε)
  refine ⟨θ, ?_⟩
  linarith

/-- The optimized likelihood of a monotypic alignment is `(1/4)^R` on every topology. -/
private theorem ml_eq {S : Type*} [Fintype S] {R : ℕ} (A : Fin R → S → Option (Fin 4))
    (hA : Monotypic A) (T : Topology S) (hT : WellFormed T) :
    mlLikelihood A T = (1 / 4 : ℝ) ^ R := by
  have hne : (Set.range (likelihood A T)).Nonempty :=
    ⟨likelihood A T (constParams halfProb T), constParams halfProb T, rfl⟩
  have hbdd : BddAbove (Set.range (likelihood A T)) := by
    refine ⟨(1 / 4 : ℝ) ^ R, ?_⟩
    rintro y ⟨θ, rfl⟩
    exact likelihood_upper A hA T hT θ
  apply le_antisymm
  · apply csSup_le hne
    rintro y ⟨θ, rfl⟩
    exact likelihood_upper A hA T hT θ
  · by_contra hlt
    simp only [mlLikelihood, not_le] at hlt
    have hdpos : 0 < (1 / 4 : ℝ) ^ R - sSup (Set.range (likelihood A T)) := sub_pos.mpr hlt
    obtain ⟨θ, hθ⟩ := exists_close A hA T
      (((1 / 4 : ℝ) ^ R - sSup (Set.range (likelihood A T))) / 2) (half_pos hdpos)
    have hle : likelihood A T θ ≤ sSup (Set.range (likelihood A T)) := le_csSup hbdd ⟨θ, rfl⟩
    linarith

/-- For a monotypic alignment of `R` sites on a finite taxon set, every rooted binary topology
has optimized Jukes–Cantor likelihood `(1/4)^R` and is therefore maximum-likelihood optimal
among all rooted binary topologies on the same taxa. Gaps are treated as missing data, sites
are independent with shared edge parameters, and substitution probabilities lie in `(0, 3/4)`.
The optimization is a supremum, which need not be attained.

Source: T. Warnow, "Standard maximum likelihood analyses of alignments with gaps can be
statistically inconsistent", PLoS Currents: Tree of Life (2012), Lemma 1 and Theorem 1,
https://doi.org/10.1371/currents.RRN1308. -/
public theorem monotypic_ml_optimal (S : Type*) [Fintype S] (R : ℕ)
    (A : Fin R → S → Option (Fin 4)) (hA : Monotypic A)
    (T : Topology S) (hT : WellFormed T) :
    mlLikelihood A T = (1 / 4 : ℝ) ^ R ∧
      ∀ U : Topology S, WellFormed U → mlLikelihood A U ≤ mlLikelihood A T := by
  constructor
  · exact ml_eq A hA T hT
  · intro U hU
    rw [ml_eq A hA U hU, ml_eq A hA T hT]

end WantedExt.Biology.MonotypicAlignmentWanted
