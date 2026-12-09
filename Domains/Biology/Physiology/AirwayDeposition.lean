/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteMarkovChain
public import Mathlib.Logic.Relation

import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Topology.UnitInterval

/-! # Markov chain model of particle deposition in the airway tree

A finite conducting-airway tree rooted at the trachea admits a particle-deposition
Markov chain with one state per segment and two absorbing states, captured and
escaped. Segment escape is the product of the three independent non-capture
probabilities. At a bifurcation, escape is divided between the two daughters by
their flow fractions; at a terminal segment it goes to the alveolar escape state.

## Main results

* `WantedExt.Biology.AirwayDepositionWanted.IsDaughter`
* `WantedExt.Biology.AirwayDepositionWanted.IsRootedBinaryTree`
* `WantedExt.Biology.AirwayDepositionWanted.segmentState`
* `WantedExt.Biology.AirwayDepositionWanted.capturedState`
* `WantedExt.Biology.AirwayDepositionWanted.escapedState`
* `WantedExt.Biology.AirwayDepositionWanted.escapeProbability`
* `WantedExt.Biology.AirwayDepositionWanted.segmentTransition`
* `WantedExt.Biology.AirwayDepositionWanted.exists_airwayDepositionChain`

Source: A. H. Sonnenberg, J. Herrmann, M. W. Grinstaff and B. Suki,
"A Markov chain model of particle deposition in the lung", Scientific Reports 10 (2020),
13573, Methods, "Adjacency matrix for realistic geometries", Equation (7), and Equations
(2)–(6), https://doi.org/10.1038/s41598-020-70171-2. -/

@[expose] public section

namespace WantedExt.Biology.AirwayDepositionWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FiniteMarkovChain

/-- `IsDaughter daughters parent child` holds when `child` is one of the two daughters
of `parent`; `daughters k = none` marks a terminal segment and
`daughters k = some (a, b)` lists the daughters `a`, `b` of `k`. -/
def IsDaughter {n : ℕ} (daughters : Fin n → Option (Fin n × Fin n))
    (parent child : Fin n) : Prop :=
  ∃ a b, daughters parent = some (a, b) ∧ (child = a ∨ child = b)

/-- Every segment is reachable from the root, which has no parent; other parents are unique. -/
def IsRootedBinaryTree {n : ℕ} (root : Fin n)
    (daughters : Fin n → Option (Fin n × Fin n)) : Prop :=
  (∀ k a b, daughters k = some (a, b) → a ≠ b) ∧
  (∀ k, Relation.ReflTransGen (IsDaughter daughters) root k) ∧
  (∀ k, ¬ IsDaughter daughters k root) ∧
  (∀ k p q, IsDaughter daughters p k → IsDaughter daughters q k → p = q)

/-- Segment states occupy the first `n` entries. -/
def segmentState {n : ℕ} (k : Fin n) : Fin (n + 1 + 1) :=
  k.castAdd 2

/-- The state collecting captured particles. -/
def capturedState (n : ℕ) : Fin (n + 1 + 1) :=
  (Fin.last n).castSucc

/-- The state collecting particles escaping into the alveolar space. -/
def escapedState (n : ℕ) : Fin (n + 1 + 1) :=
  Fin.last (n + 1)

/-- Escape under independent sedimentation, impaction and diffusion capture mechanisms. -/
def escapeProbability {n : ℕ} (pSed pImp pDiff : Fin n → ℝ) (k : Fin n) : ℝ :=
  (1 - pSed k) * (1 - pImp k) * (1 - pDiff k)

/-- The transition row of segment `k`: to the captured state with probability
`1 - escapeProbability k`; for a terminal segment, to the escaped state with probability
`escapeProbability k`; for a segment with daughters `a`, `b`, to `segmentState a` with
probability `escapeProbability k * flow a` and to `segmentState b` with probability
`escapeProbability k * flow b`; every other entry is zero. -/
def segmentTransition {n : ℕ} (daughters : Fin n → Option (Fin n × Fin n))
    (pSed pImp pDiff flow : Fin n → ℝ) (k : Fin n) (j : Fin (n + 1 + 1)) : ℝ :=
  if j = capturedState n then 1 - escapeProbability pSed pImp pDiff k
  else match daughters k with
    | none =>
        if j = escapedState n then escapeProbability pSed pImp pDiff k else 0
    | some (a, b) =>
        if j = segmentState a then escapeProbability pSed pImp pDiff k * flow a
        else if j = segmentState b then escapeProbability pSed pImp pDiff k * flow b
        else 0

private theorem escape_mem_Icc {n : ℕ} {pSed pImp pDiff : Fin n → ℝ}
    (hSed : ∀ k, pSed k ∈ Set.Icc 0 1) (hImp : ∀ k, pImp k ∈ Set.Icc 0 1)
    (hDiff : ∀ k, pDiff k ∈ Set.Icc 0 1) (k : Fin n) :
    escapeProbability pSed pImp pDiff k ∈ Set.Icc 0 1 := by
  simp only [escapeProbability]
  exact unitInterval.mul_mem
    (unitInterval.mul_mem (Set.Icc.mem_iff_one_sub_mem.mp (hSed k))
      (Set.Icc.mem_iff_one_sub_mem.mp (hImp k)))
    (Set.Icc.mem_iff_one_sub_mem.mp (hDiff k))

private theorem segmentState_val {n : ℕ} (k : Fin n) :
    (segmentState k).val = k.val :=
  Fin.val_castAdd 2 k

private theorem capturedState_val (n : ℕ) : (capturedState n).val = n := by
  change ((Fin.last n).castSucc).val = n
  rw [Fin.val_castSucc, Fin.val_last]

private theorem escapedState_val (n : ℕ) : (escapedState n).val = n + 1 :=
  Fin.val_last (n + 1)

private theorem segmentState_ne_capturedState {n : ℕ} (k : Fin n) :
    segmentState k ≠ capturedState n := by
  intro h
  have h1 : (segmentState k).val = (capturedState n).val := congrArg Fin.val h
  rw [segmentState_val, capturedState_val] at h1
  have hk := k.isLt
  omega

private theorem segmentState_ne_escapedState {n : ℕ} (k : Fin n) :
    segmentState k ≠ escapedState n := by
  intro h
  have h1 : (segmentState k).val = (escapedState n).val := congrArg Fin.val h
  rw [segmentState_val, escapedState_val] at h1
  have hk := k.isLt
  omega

private theorem capturedState_ne_escapedState (n : ℕ) :
    capturedState n ≠ escapedState n := by
  intro h
  have h1 : (capturedState n).val = (escapedState n).val := congrArg Fin.val h
  rw [capturedState_val, escapedState_val] at h1
  omega

private theorem segmentState_injective {n : ℕ} :
    Function.Injective (@segmentState n) :=
  Fin.castAdd_injective n 2

private theorem segmentTransition_nonneg {n : ℕ}
    {daughters : Fin n → Option (Fin n × Fin n)} {pSed pImp pDiff flow : Fin n → ℝ}
    (hSed : ∀ k, pSed k ∈ Set.Icc 0 1) (hImp : ∀ k, pImp k ∈ Set.Icc 0 1)
    (hDiff : ∀ k, pDiff k ∈ Set.Icc 0 1)
    (hFlow : ∀ k a b, daughters k = some (a, b) →
      0 ≤ flow a ∧ 0 ≤ flow b ∧ flow a + flow b = 1)
    (k : Fin n) (j : Fin (n + 1 + 1)) :
    0 ≤ segmentTransition daughters pSed pImp pDiff flow k j := by
  obtain ⟨he0, he1⟩ := escape_mem_Icc hSed hImp hDiff k
  simp only [segmentTransition]
  by_cases hjc : j = capturedState n
  · rw [ite_eq_left hjc]
    linarith
  · rw [ite_eq_right hjc]
    cases hk : daughters k
    · dsimp only
      by_cases hje : j = escapedState n
      · rw [ite_eq_left hje]
        linarith
      · rw [ite_eq_right hje]
    · rename_i p
      cases p with
      | mk a b =>
        dsimp only
        obtain ⟨hfa0, hfb0, -⟩ := hFlow k a b hk
        by_cases hja : j = segmentState a
        · rw [ite_eq_left hja]
          exact mul_nonneg he0 hfa0
        · rw [ite_eq_right hja]
          by_cases hjb : j = segmentState b
          · rw [ite_eq_left hjb]
            exact mul_nonneg he0 hfb0
          · rw [ite_eq_right hjb]

private theorem segmentTransition_row_sum {n : ℕ}
    {daughters : Fin n → Option (Fin n × Fin n)} {pSed pImp pDiff flow : Fin n → ℝ}
    (hNe : ∀ k a b, daughters k = some (a, b) → a ≠ b)
    (hFlow : ∀ k a b, daughters k = some (a, b) →
      0 ≤ flow a ∧ 0 ≤ flow b ∧ flow a + flow b = 1)
    (k : Fin n) :
    ∑ j, segmentTransition daughters pSed pImp pDiff flow k j = 1 := by
  by_cases hk : ∃ a b, daughters k = some (a, b)
  · obtain ⟨a, b, hab⟩ := hk
    have hab_ne : a ≠ b := hNe k a b hab
    have hseg_ne : segmentState a ≠ segmentState b :=
      fun h => hab_ne (segmentState_injective h)
    obtain ⟨-, -, hfab⟩ := hFlow k a b hab
    have hcap_a : capturedState n ≠ segmentState a :=
      Ne.symm (segmentState_ne_capturedState a)
    have hcap_b : capturedState n ≠ segmentState b :=
      Ne.symm (segmentState_ne_capturedState b)
    have hseg_capt_a : segmentState a ≠ capturedState n :=
      segmentState_ne_capturedState a
    have hseg_capt_b : segmentState b ≠ capturedState n :=
      segmentState_ne_capturedState b
    have hseg_ne_symm : segmentState b ≠ segmentState a := Ne.symm hseg_ne
    have hrow : ∀ j, segmentTransition daughters pSed pImp pDiff flow k j =
        (if j = capturedState n then 1 - escapeProbability pSed pImp pDiff k else 0) +
        (if j = segmentState a then escapeProbability pSed pImp pDiff k * flow a else 0) +
        (if j = segmentState b then escapeProbability pSed pImp pDiff k * flow b else 0) := by
      intro j
      simp only [segmentTransition, hab]
      by_cases hjc : j = capturedState n <;> by_cases hja : j = segmentState a <;>
        by_cases hjb : j = segmentState b
      · exact absurd (hjc.symm.trans hja) hcap_a
      · exact absurd (hjc.symm.trans hja) hcap_a
      · exact absurd (hjc.symm.trans hjb) hcap_b
      · simp [hjc, hcap_a, hcap_b]
      · exact absurd (hja.symm.trans hjb) hseg_ne
      · simp [hja, hseg_capt_a, hseg_ne]
      · simp [hjb, hseg_capt_b, hseg_ne_symm]
      · simp [hjc, hja, hjb]
    calc ∑ j, segmentTransition daughters pSed pImp pDiff flow k j
          = ∑ j, ((if j = capturedState n then 1 - escapeProbability pSed pImp pDiff k else 0) +
            (if j = segmentState a then escapeProbability pSed pImp pDiff k * flow a else 0) +
            (if j = segmentState b then escapeProbability pSed pImp pDiff k * flow b else 0)) :=
            Finset.sum_congr rfl (fun j _ => hrow j)
        _ = (∑ j, (if j = capturedState n then 1 - escapeProbability pSed pImp pDiff k else 0)) +
            (∑ j, (if j = segmentState a then
              escapeProbability pSed pImp pDiff k * flow a else 0)) +
            (∑ j, (if j = segmentState b then
              escapeProbability pSed pImp pDiff k * flow b else 0)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (1 - escapeProbability pSed pImp pDiff k) +
            escapeProbability pSed pImp pDiff k * flow a +
            escapeProbability pSed pImp pDiff k * flow b := by
            rw [Fintype.sum_ite_eq', Fintype.sum_ite_eq', Fintype.sum_ite_eq']
        _ = 1 := by linear_combination escapeProbability pSed pImp pDiff k * hfab
  · have hknone : daughters k = none := by
      cases h : daughters k
      · rfl
      · rename_i v
        cases v with
        | mk a b => exact absurd ⟨a, b, h⟩ hk
    have hcap_esc : capturedState n ≠ escapedState n := capturedState_ne_escapedState n
    have hesc_cap : escapedState n ≠ capturedState n :=
      Ne.symm (capturedState_ne_escapedState n)
    have hrow : ∀ j, segmentTransition daughters pSed pImp pDiff flow k j =
        (if j = capturedState n then 1 - escapeProbability pSed pImp pDiff k else 0) +
        (if j = escapedState n then escapeProbability pSed pImp pDiff k else 0) := by
      intro j
      simp only [segmentTransition, hknone]
      by_cases hjc : j = capturedState n <;> by_cases hje : j = escapedState n
      · exact absurd (hjc.symm.trans hje) hcap_esc
      · simp [hjc, hcap_esc]
      · simp [hje, hesc_cap]
      · simp [hjc, hje]
    calc ∑ j, segmentTransition daughters pSed pImp pDiff flow k j
          = ∑ j, ((if j = capturedState n then 1 - escapeProbability pSed pImp pDiff k else 0) +
            (if j = escapedState n then escapeProbability pSed pImp pDiff k else 0)) :=
            Finset.sum_congr rfl (fun j _ => hrow j)
        _ = (∑ j, (if j = capturedState n then 1 - escapeProbability pSed pImp pDiff k else 0)) +
            (∑ j, (if j = escapedState n then escapeProbability pSed pImp pDiff k else 0)) := by
            rw [Finset.sum_add_distrib]
        _ = (1 - escapeProbability pSed pImp pDiff k) +
            escapeProbability pSed pImp pDiff k := by
            rw [Fintype.sum_ite_eq', Fintype.sum_ite_eq']
        _ = 1 := by ring

private def airwayProb {n : ℕ} (daughters : Fin n → Option (Fin n × Fin n))
    (pSed pImp pDiff flow : Fin n → ℝ) (i j : Fin (n + 1 + 1)) : ℝ :=
  if i = capturedState n then (if j = capturedState n then 1 else 0)
  else if i = escapedState n then (if j = escapedState n then 1 else 0)
  else if h : i.val < n then segmentTransition daughters pSed pImp pDiff flow ⟨i.val, h⟩ j
  else (if j = capturedState n then 1 else 0)

private theorem airwayProb_segment {n : ℕ}
    {daughters : Fin n → Option (Fin n × Fin n)} {pSed pImp pDiff flow : Fin n → ℝ}
    (k : Fin n) (j : Fin (n + 1 + 1)) :
    airwayProb daughters pSed pImp pDiff flow (segmentState k) j =
      segmentTransition daughters pSed pImp pDiff flow k j := by
  have hlt : (segmentState k).val < n := by
    rw [segmentState_val]
    exact k.isLt
  have hkk : (⟨(segmentState k).val, hlt⟩ : Fin n) = k := by
    rw [Fin.ext_iff]
    exact segmentState_val k
  unfold airwayProb
  rw [ite_eq_right (segmentState_ne_capturedState k),
    ite_eq_right (segmentState_ne_escapedState k), dite_eq_left hlt, hkk]

private theorem airwayProb_captured {n : ℕ}
    {daughters : Fin n → Option (Fin n × Fin n)} {pSed pImp pDiff flow : Fin n → ℝ}
    (j : Fin (n + 1 + 1)) :
    airwayProb daughters pSed pImp pDiff flow (capturedState n) j =
      (if j = capturedState n then 1 else 0) := by
  unfold airwayProb
  rw [ite_eq_left rfl]

private theorem airwayProb_escaped {n : ℕ}
    {daughters : Fin n → Option (Fin n × Fin n)} {pSed pImp pDiff flow : Fin n → ℝ}
    (j : Fin (n + 1 + 1)) :
    airwayProb daughters pSed pImp pDiff flow (escapedState n) j =
      (if j = escapedState n then 1 else 0) := by
  unfold airwayProb
  rw [ite_eq_right (Ne.symm (capturedState_ne_escapedState n)), ite_eq_left rfl]

private def airwayMatrix {n : ℕ} (daughters : Fin n → Option (Fin n × Fin n))
    (pSed pImp pDiff flow : Fin n → ℝ)
    (hNe : ∀ k a b, daughters k = some (a, b) → a ≠ b)
    (hSed : ∀ k, pSed k ∈ Set.Icc 0 1) (hImp : ∀ k, pImp k ∈ Set.Icc 0 1)
    (hDiff : ∀ k, pDiff k ∈ Set.Icc 0 1)
    (hFlow : ∀ k a b, daughters k = some (a, b) →
      0 ≤ flow a ∧ 0 ≤ flow b ∧ flow a + flow b = 1) :
    StochasticMatrix (n + 1) where
  prob := airwayProb daughters pSed pImp pDiff flow
  nonneg := fun i j => by
    simp only [airwayProb]
    by_cases hi_capt : i = capturedState n
    · rw [ite_eq_left hi_capt]
      split_ifs <;> simp
    · rw [ite_eq_right hi_capt]
      by_cases hi_esc : i = escapedState n
      · rw [ite_eq_left hi_esc]
        split_ifs <;> simp
      · rw [ite_eq_right hi_esc]
        by_cases hlt : i.val < n
        · rw [dite_eq_left hlt]
          exact segmentTransition_nonneg hSed hImp hDiff hFlow _ _
        · rw [dite_eq_right hlt]
          split_ifs <;> simp
  row_sum := fun i => by
    simp only [airwayProb]
    by_cases hi_capt : i = capturedState n
    · simp only [ite_eq_left hi_capt]
      exact Fintype.sum_ite_eq' _ _
    · simp only [ite_eq_right hi_capt]
      by_cases hi_esc : i = escapedState n
      · simp only [ite_eq_left hi_esc]
        exact Fintype.sum_ite_eq' _ _
      · simp only [ite_eq_right hi_esc]
        have hlt : i.val < n := by
          have hne1 : i.val ≠ n := fun h => hi_capt (Fin.ext_iff.mpr (by
            rw [h]
            exact (capturedState_val n).symm))
          have hne2 : i.val ≠ n + 1 := fun h => hi_esc (Fin.ext_iff.mpr (by
            rw [h]
            exact (escapedState_val n).symm))
          have hi := i.isLt
          omega
        simp only [dite_eq_left hlt]
        exact segmentTransition_row_sum hNe hFlow _

private abbrev stateSpace (n : ℕ) (_ : ℕ) : Type := Fin (n + 1 + 1)

private noncomputable def chainStep {n : ℕ} (P : StochasticMatrix (n + 1)) (t : ℕ) :
    Kernel (Π i : ↥(Finset.Iic t), stateSpace n ↑i) (Fin (n + 1 + 1)) :=
  (finiteChainKernel P).comap (fun z => z ⟨t, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

private theorem chainStep_singleton {n : ℕ} (P : StochasticMatrix (n + 1)) (t : ℕ)
    (z : Π i : ↥(Finset.Iic t), stateSpace n ↑i) (j : Fin (n + 1 + 1)) :
    (chainStep P t z) {j} = ENNReal.ofReal (P.prob (z ⟨t, Finset.mem_Iic.mpr le_rfl⟩) j) := by
  have h := finiteChainKernel_apply P (z ⟨t, Finset.mem_Iic.mpr le_rfl⟩) ({j} : Finset _)
  rw [Finset.coe_singleton, Finset.sum_singleton] at h
  exact h

/-- A finite conducting-airway tree rooted at the trachea admits the particle-deposition
Markov chain with one state per segment and two absorbing states, captured and
escaped. Segment escape is the product of the three independent non-capture probabilities.
At a bifurcation, escape is divided between the two daughters by their flow fractions;
at a terminal segment it goes to the alveolar escape state. Capture has the complementary
probability, and every unspecified transition is zero. The particle starts at the root.

The three deposition probabilities are physical inputs computed from classical tube-flow
formulas for sedimentation, inertial impaction and diffusion. Independence is encoded by
`escapeProbability`. Daughter flow fractions may be obtained from downstream Poiseuille
input resistances (in inverse proportion to resistance), or from computational fluid dynamics.
The root binder supplies nonemptiness; a probability measure and filtration supply the
probability-space and measurability conditions needed by `IsFiniteMarkovChain`.

Source: A. H. Sonnenberg, J. Herrmann, M. W. Grinstaff and B. Suki,
"A Markov chain model of particle deposition in the lung", Scientific Reports 10 (2020),
13573, Methods, "Adjacency matrix for realistic geometries", Equation (7), and Equations
(2)–(6), https://doi.org/10.1038/s41598-020-70171-2. -/
public theorem exists_airwayDepositionChain (n : ℕ) (root : Fin n)
    (daughters : Fin n → Option (Fin n × Fin n))
    (pSed pImp pDiff flow : Fin n → ℝ)
    (hTree : IsRootedBinaryTree root daughters)
    (hSed : ∀ k, pSed k ∈ Set.Icc 0 1)
    (hImp : ∀ k, pImp k ∈ Set.Icc 0 1)
    (hDiff : ∀ k, pDiff k ∈ Set.Icc 0 1)
    (hFlow : ∀ k a b, daughters k = some (a, b) →
      0 ≤ flow a ∧ 0 ≤ flow b ∧ flow a + flow b = 1) :
    ∃ P : StochasticMatrix (n + 1),
      (∀ k j, P.prob (segmentState k) j =
        segmentTransition daughters pSed pImp pDiff flow k j) ∧
      (∀ j, P.prob (capturedState n) j = if j = capturedState n then 1 else 0) ∧
      (∀ j, P.prob (escapedState n) j = if j = escapedState n then 1 else 0) ∧
      ∃ μ : Measure (ℕ → Fin (n + 1 + 1)), IsProbabilityMeasure μ ∧
        ∃ ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin (n + 1 + 1))),
          IsFiniteMarkovChain (fun t ω => ω t) P ℱ μ ∧
          ∀ᵐ ω ∂μ, ω 0 = segmentState root := by
  refine ⟨airwayMatrix daughters pSed pImp pDiff flow hTree.1 hSed hImp hDiff hFlow,
    ?_, ?_, ?_, ?_⟩
  · intro k j
    change airwayProb daughters pSed pImp pDiff flow (segmentState k) j = _
    exact airwayProb_segment k j
  · intro j
    change airwayProb daughters pSed pImp pDiff flow (capturedState n) j = _
    exact airwayProb_captured j
  · intro j
    change airwayProb daughters pSed pImp pDiff flow (escapedState n) j = _
    exact airwayProb_escaped j
  · set P := airwayMatrix daughters pSed pImp pDiff flow hTree.1 hSed hImp hDiff hFlow
    have hκ : ∀ t, IsMarkovKernel (chainStep P t) :=
      fun t => Kernel.IsMarkovKernel.comap (finiteChainKernel P)
        (measurable_pi_apply (⟨t, Finset.mem_Iic.mpr le_rfl⟩ : ↥(Finset.Iic t)))
    refine ⟨Kernel.traj (X := stateSpace n) (chainStep P) 0 (fun _ => segmentState root),
      inferInstance, Filtration.piLE (X := stateSpace n), ?_, ?_⟩
    · constructor
      · intro t
        rw [Filtration.piLE_eq_comap_frestrictLe]
        exact (measurable_pi_apply (⟨t, Finset.mem_Iic.mpr le_rfl⟩ : ↥(Finset.Iic t))).comp
          (comap_measurable (Preorder.frestrictLe t))
      · intro t j
        have hg : Measurable (fun y : (s : ℕ) → stateSpace n s => y (t + 1)) :=
          measurable_pi_apply _
        have hS : MeasurableSet ((fun y : (s : ℕ) → stateSpace n s => y (t + 1)) ⁻¹' {j}) :=
          hg (measurableSet_singleton j)
        have hf : (fun y : (s : ℕ) → stateSpace n s => if y (t + 1) = j then (1 : ℝ) else 0) =
            (((fun y : (s : ℕ) → stateSpace n s => y (t + 1)) ⁻¹' {j}).indicator 1) := by
          funext y
          by_cases h : y (t + 1) = j <;> simp [h]
        have hInt : Integrable
            (fun y : (s : ℕ) → stateSpace n s => if y (t + 1) = j then (1 : ℝ) else 0)
            (Kernel.traj (X := stateSpace n) (chainStep P) 0 (fun _ => segmentState root)) := by
          rw [hf]
          exact (integrable_const 1).indicator hS
        have hCE := Kernel.condExp_traj (X := stateSpace n) (Nat.zero_le t) hInt
        refine hCE.trans ?_
        filter_upwards with x
        show ∫ y, (if y (t + 1) = j then (1 : ℝ) else 0) ∂(Kernel.traj (X := stateSpace n)
          (chainStep P) t (Preorder.frestrictLe t x)) = P.prob (x t) j
        have hfin : (Preorder.frestrictLe t x) ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = x t := rfl
        rw [hf, integral_indicator_one hS, Measure.real_def, ← Measure.map_apply hg
          (measurableSet_singleton j), ← Kernel.map_apply _ hg _, Kernel.map_traj_succ_self,
          chainStep_singleton, ENNReal.toReal_ofReal (P.nonneg _ _), hfin]
    · have hg0 : Measurable (fun ω : (s : ℕ) → stateSpace n s => ω 0) :=
        measurable_pi_apply _
      have hmap : Measure.map (fun ω : (s : ℕ) → stateSpace n s => ω 0)
          (Kernel.traj (X := stateSpace n) (chainStep P) 0 (fun _ => segmentState root)) =
          Measure.dirac (segmentState root) := by
        have h1 : (fun ω : (s : ℕ) → stateSpace n s => ω 0) =
            (fun z : Π i : ↥(Finset.Iic 0), stateSpace n ↑i => z ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
              Preorder.frestrictLe 0 := rfl
        rw [h1, ← Measure.map_map (measurable_pi_apply _) (Preorder.measurable_frestrictLe 0),
          Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
          Measure.map_dirac]
      have hSmeas : MeasurableSet {ω : (s : ℕ) → stateSpace n s | ω 0 = segmentState root} := by
        have h : {ω : (s : ℕ) → stateSpace n s | ω 0 = segmentState root} =
            (fun ω : (s : ℕ) → stateSpace n s => ω 0) ⁻¹' {segmentState root} := by
          ext ω
          simp
        rw [h]
        exact hg0 (measurableSet_singleton _)
      have hmem : {ω : (s : ℕ) → stateSpace n s | ω 0 = segmentState root} ∈
          MeasureTheory.ae (Kernel.traj (X := stateSpace n) (chainStep P) 0
            (fun _ => segmentState root)) := by
        rw [mem_ae_iff_prob_eq_one hSmeas]
        have h : {ω : (s : ℕ) → stateSpace n s | ω 0 = segmentState root} =
            (fun ω : (s : ℕ) → stateSpace n s => ω 0) ⁻¹' {segmentState root} := by
          ext ω
          simp
        rw [h, ← Measure.map_apply hg0 (measurableSet_singleton _), hmap,
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp
      exact hmem

end WantedExt.Biology.AirwayDepositionWanted
