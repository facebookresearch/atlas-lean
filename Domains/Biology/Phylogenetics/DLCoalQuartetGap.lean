/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation

/-!
# Quartet observations under duplication, loss and bounded coalescence

The species tree is planted; vertices (including the first split) are named by their paths
from the first split. A zero-length stem gives the convention of starting at that split.
The forward recursion records *all* copies crossing species vertices, even ones with no
extant descendants. The backward recursion starts a lineage only at an extant copy. It
conditions the ordinary coalescent separately for each realized locus tree, not the joint
law of locus trees and gene trees. Unselected copies carry empty sets of quartet labels,
but remain distinct lineages in the coalescent.

Sources: M. Hill, B. Legried, S. Roch, “Species tree estimation under joint modeling of
coalescence and duplication: sample complexity of quartet methods”, arXiv:2007.06697v1
(2020), §§2.1, 3, 4.1 and 4.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)
open MathlibExt.Biology.PopulationGenetics.Coalescent (randomJoining)
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
  (branchStep cladesAlong DisplaysSplit)
open MathlibExt.Probability.LinearBirthDeath
open scoped ENNReal NNReal

namespace Biology.Phylogenetics.DLCoal

private def positions (tipsOnly : Bool) : PlaneTree Unit → List (List Bool)
  | .leaf _ => [[]]
  | .node l r => (if tipsOnly then [] else [[]]) ++
      (positions tipsOnly l).map (false :: ·) ++ (positions tipsOnly r).map (true :: ·)

/-- A rooted binary species tree with positive coalescent-unit lengths on its branches,
a nonnegative optional stem at `[]`, and nonnegative per-copy duplication and loss rates.
`false` and `true` select the two children; only lengths of actual vertices matter.
Species are leaf addresses, so they are labeled distinctly without a labeling hypothesis.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §2.1. -/
structure Model where
  shape : PlaneTree Unit
  edge : List Bool → ℝ≥0
  branch_pos : ∀ v ∈ positions false shape, v ≠ [] → 0 < edge v
  birth : ℝ≥0
  loss : ℝ≥0

/-- Four distinct extant species: the four addresses `q 0, …, q 3` are distinct leaves of
`m.shape`. The order corresponds to the names `A,B,C,D`, not the ordering of the tree.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §3. -/
def Model.IsQuartet (m : Model) (q : Fin 4 → List Bool) : Prop :=
  Function.Injective q ∧ ∀ j, q j ∈ positions true m.shape

/-- The address of the most recent common ancestor of two vertices is their longest common
prefix. This definition on arbitrary paths needs no validity hypothesis.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §§3.1–3.2 (tree interpretation). -/
def ancestor : List Bool → List Bool → List Bool
  | x :: xs, y :: ys => if x = y then x :: ancestor xs ys else []
  | _, _ => []

private def distance (m : Model) (v : List Bool) : ℝ :=
  (v.inits.map fun p => (m.edge p : ℝ)).sum

/-- The depth `Δ` is the largest root-to-vertex distance, including the stem. The root
where the initial copy starts has distance zero. Edge lengths in `m` are nonnegative.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §§2.2 and 4.1. -/
def Model.depth (m : Model) : ℝ :=
  ((positions false m.shape).map (distance m)).foldr max 0

/-- The minimum species branch length `f`, including the stem if present (positive length).
A tree with no edges has value zero, the real infimum of the empty set in Lean.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §§2.2 and 4.1. -/
def Model.minBranch (m : Model) : ℝ :=
  sInf {t | ∃ v ∈ positions false m.shape, (v ≠ [] ∨ m.edge [] ≠ 0) ∧ t = (m.edge v : ℝ)}

/-- The largest expected number `α` of locus copies at a species vertex. The top of the stem
starts with one copy. At distance `d` the marginal is the linear birth–death law from one
founder, so its expectation is the sum of `n` times Kendall's probability of `n` copies.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §4.1, Lemma 14. -/
def Model.maxExpectedCopies (m : Model) : ℝ :=
  ((positions false m.shape).map fun v =>
    ∑' n : ℕ, (n : ℝ) * prob m.birth m.loss (distance m v) n).foldr max 1

private lemma foldMax_le {xs : List ℝ} {z b : ℝ} (hz : z ≤ b) (h : ∀ x ∈ xs, x ≤ b) :
    xs.foldr max z ≤ b := by
  induction xs with
  | nil => exact hz
  | cons x xs ih =>
    exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private lemma le_foldMax {xs : List ℝ} {x : ℝ} (z : ℝ) (hx : x ∈ xs) :
    x ≤ xs.foldr max z := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

/-- For a tree with nonnegative edge lengths and nonnegative per-copy rates `λ, μ` started
from one copy, the largest vertex mean is at most `max 1 (exp ((λ - μ) * Δ))`. The estimate
also holds for equal rates, since the fixed-time birth–death mean is then one.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §4.1, Lemma 14. -/
theorem maxExpectedCopies_le (m : Model) :
    m.maxExpectedCopies ≤ max 1 (Real.exp (((m.birth : ℝ) - m.loss) * m.depth)) := by
  apply foldMax_le (le_max_left ..)
  intro x hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  have hd : 0 ≤ distance m v := List.sum_nonneg fun a ha => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    exact (m.edge p).coe_nonneg
  rw [(hasSum_mul_prob m.birth.coe_nonneg m.loss.coe_nonneg hd).tsum_eq]
  by_cases h : 0 ≤ (m.birth : ℝ) - m.loss
  · apply le_trans _ (le_max_right ..)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_foldMax 0 (List.mem_map.mpr ⟨v, hv, rfl⟩)) h)
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hd)).trans
      (le_max_left ..)

/-- For `I ≥ 1` lineage counts `Nⱼ` with positive total `J`, the collision probability
of two independent draws proportional to `Nⱼ` is `∑ Nⱼ²/J² ≥ 1/I`. Zero individual counts
are allowed. This is the fixed-count step, before taking the conditional expectation.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §3, proofs of Lemmas 1 and 7. -/
theorem lineageCollision_lower {I : ℕ} (N : Fin I → ℕ) (hJ : 0 < ∑ j, (N j : ℝ)) :
    1 / (I : ℝ) ≤ (∑ j, (N j : ℝ) ^ 2) / (∑ j, (N j : ℝ)) ^ 2 := by
  have hI : 0 < I := by
    by_contra! h
    have : I = 0 := by omega
    subst I
    simp at hJ
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin I => (1 : ℝ))
    (fun j => (N j : ℝ))
  rw [div_le_div_iff₀ (by exact_mod_cast hI) (sq_pos_of_pos hJ)]
  simpa [mul_comm] using hc

/-- For one founder with nonnegative duplication rate `b`, larger loss rate `d`, and elapsed
`time t ≥ 0`, survival at `t` has probability at least `exp ((b - d) t) (1 - b/d)`.
This single-path estimate does not assume independent survival along shared species edges.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, proof of §4.1, Lemma 13. -/
theorem founderSurvival_subcritical {b d t : ℝ} (hb : 0 ≤ b) (hbd : b < d) (ht : 0 ≤ t) :
    Real.exp ((b - d) * t) * (1 - b / d) ≤ 1 - extinctionProb b d t := by
  rw [one_sub_extinctionProb_of_ne hb ht hbd.ne]
  set E := Real.exp ((b - d) * t)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have hd : 0 < d := hb.trans_lt hbd
  have hdE : 0 < d - b * E := by nlinarith [mul_le_mul_of_nonneg_left hE1 hb]
  have hnum : 0 ≤ (d - b) * E := mul_nonneg (by linarith) hE
  calc
    E * (1 - b / d) = (d - b) * E / d := by field_simp; ring
    _ ≤ (d - b) * E / (d - b * E) :=
      div_le_div_of_nonneg_left hnum hdE (by nlinarith [mul_nonneg hb hE])
    _ = (b - d) * E / (b * E - d) := by
      rw [← neg_div_neg_eq ((b - d) * E) (b * E - d)]
      congr 1 <;> ring

/-- For a nonnegative loss rate `d`, greater duplication rate `b`, and time `t ≥ 0`, a
single founder has survival probability at least `1 - d/b` at `t`, including pure birth.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, proof of §4.1, Lemma 13. -/
theorem founderSurvival_supercritical {b d t : ℝ} (hd : 0 ≤ d) (hdb : d < b) (ht : 0 ≤ t) :
    1 - d / b ≤ 1 - extinctionProb b d t := by
  have hb : 0 < b := hd.trans_lt hdb
  rw [one_sub_extinctionProb_of_ne hb.le ht hdb.ne']
  set E := Real.exp ((b - d) * t)
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg (by linarith) ht)
  have hden : 0 < b * E - d := by nlinarith [mul_le_mul_of_nonneg_left hE hb.le]
  rw [one_sub_div hb.ne', div_le_div_iff₀ hb hden]
  nlinarith [mul_nonneg (sub_nonneg.mpr hdb.le) hd]

/-- Under the survival-conditioned probability measure `P`, let `I` be the ancestral copy
count as a real-valued integrable variable, at least one almost surely. Its inverse third
moment is at least the inverse cube of its mean. No upper bound on the copy count is needed.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §4.3, Lemma 17, equation (19). -/
theorem inverseCube_mean_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {I : Ω → ℝ} (hI : Integrable I P) (hpos : ∀ᵐ w ∂P, 1 ≤ I w) :
    1 / (∫ w, I w ∂P) ^ 3 ≤ ∫ w, 1 / (I w) ^ 3 ∂P := by
  let M := ∫ w, I w ∂P
  have hM1 : 1 ≤ M := by simpa [M] using integral_mono_ae (integrable_const (1 : ℝ)) hI hpos
  have hM : 0 < M := by linarith
  have hInv : Integrable (fun w => 1 / (I w) ^ 3) P := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact aestronglyMeasurable_const.div (hI.aestronglyMeasurable.pow 3)
    · filter_upwards [hpos] with w hw
      have hw' : 0 < I w := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (div_le_one (pow_pos hw' 3)).mpr (one_le_pow₀ hw)
  have hInt := (integrable_const (μ := P) (4 * M)).sub (hI.const_mul 3)
  calc
    1 / M ^ 3 = (4 * M - 3 * M) / M ^ 4 := by field_simp; ring
    _ = ∫ w, (4 * M - 3 * I w) / M ^ 4 ∂P := by
      rw [integral_div, integral_sub (integrable_const _) (hI.const_mul _), integral_const_mul]
      simp [M]
    _ ≤ _ := by
      apply integral_mono_ae (hInt.div_const _) hInv
      filter_upwards [hpos] with w hw
      have hx : 0 < I w := by linarith
      apply (div_le_div_iff₀ (pow_pos hM 4) (pow_pos hx 3)).mpr
      nlinarith only [mul_nonneg (sq_nonneg (I w - M))
        (show 0 ≤ 3 * I w ^ 2 + 2 * M * I w + M ^ 2 by positivity)]

-- A fork tagged with a species address is a speciation. At a duplication (`none`),
-- the first child is the daughter. The two independent child histories are exchangeable.
private inductive Locus where
  | lost
  | tip (species : List Bool)
  | fork (time : ℝ) (species : Option (List Bool)) (left right : Locus)

-- Nonnegative integration over finite histories. The cutoff discards an unfinished
-- history, rather than substituting extinction for it. Taking the supremum removes it.
private def forward (m : Model) : ℕ → PlaneTree Unit → List Bool → ℝ →
    (Locus → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _, _, _ => 0
  | k + 1, tree, p, t, g =>
    let noEvent := fun u : ℝ => ENNReal.ofReal (Real.exp (-((m.birth : ℝ) + m.loss) * u))
    let atVertex := match tree with
      | .leaf _ => g (.tip p)
      | .node a b =>
        forward m k a (p ++ [false]) (m.edge (p ++ [false])) fun l =>
        forward m k b (p ++ [true]) (m.edge (p ++ [true])) fun r => g (.fork t (some p) l r)
    noEvent t * atVertex + ∫⁻ u in Set.Ioo 0 t, noEvent u *
      ((m.loss : ℝ≥0∞) * g .lost + (m.birth : ℝ≥0∞) *
        forward m k tree p (t - u) fun l =>
        forward m k tree p (t - u) fun r => g (.fork u none l r))

private def locusMean (m : Model) (g : Locus → ℝ) : ℝ :=
  (⨆ k, forward m k m.shape [] (m.edge []) (fun h => ENNReal.ofReal (g h))).toReal

-- Raw locus addresses of the copies crossing species vertex `v`. An extinct subtree
-- contributes no tips, but earlier species vertices on its path still count.
private def copiesAt (v p : List Bool) : Locus → List (List Bool)
  | .lost => []
  | .tip w => if v = w then [p] else []
  | .fork _ s l r => (if s = some v then [p] else []) ++
      copiesAt v (p ++ [false]) l ++ copiesAt v (p ++ [true]) r

private abbrev Blocks := List (Finset (Fin 4))
private abbrev Clades := Finset (Finset (Fin 4))

-- Unnormalized Kingman expectation, killing a history exactly when a daughter sends
-- multiple lineages past its top. No lineage starts in a lost copy.
private def coal (chosen : Fin 4 → List Bool) (p : List Bool) (daughter : Bool) :
    Locus → (Blocks → Clades → ℝ) → ℝ
  | .lost, k => k [] ∅
  | .tip _, k =>
    let b := Finset.univ.filter fun j => chosen j = p
    k [b] {b}
  | .fork t s l r, k =>
    coal chosen (p ++ [false]) s.isNone l fun bl al =>
    coal chosen (p ++ [true]) false r fun br ar =>
      let bs := bl ++ br
      if bs.isEmpty then k [] (al ∪ ar) else
        branchStep t bs.length bs (al ∪ ar) fun j bs' cs =>
          if daughter && decide (1 < j) then 0 else k bs' cs

private def geneWeight (h : Locus) (chosen : Fin 4 → List Bool) (event : Clades → ℝ) : ℝ :=
  coal chosen [] false h fun bs cs =>
    ∫ hist, event (cs ∪ cladesAlong bs hist (bs.length - 1)) ∂randomJoining bs.length

/-- The fine conditioning atom fixes `I` outgoing locus copies at species vertex `R` and
all four extant counts `X`. Only atoms of positive mass enter the conditional gap results.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §§3.1–3.2. -/
structure Stratum where
  vertex : List Bool
  lineages : ℕ
  counts : Fin 4 → ℕ

/-- Observations of four uniformly sampled gene copies: `any` accepts all samples;
`same R u v` tests whether `u,v` descend from the same locus at `R`; `split u v` tests
whether `{u,v}` or its complement is a clade of the restricted gene tree (distinct `u,v`).
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §§3.1–3.2. -/
inductive Observation where
  | any
  | same (vertex : List Bool) (u v : Fin 4)
  | split (u v : Fin 4)

private def sampleMean (xs : List (List Bool)) (g : List Bool → ℝ) : ℝ :=
  (xs.map g).sum / xs.length

/-- Joint mass of the event that all four species have surviving copies, the optional
fine atom `s` holds, and observation `e` occurs. Given the locus history, one extant copy
per species is selected independently and uniformly. For a split, the Kingman history
weight satisfying all daughter constraints is normalized *at that locus history*.
Empty copy lists give zero mass (real division by zero). For the quartet interpretation
`q` must list four distinct leaves. The initial locus count is one.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §§2.1, 3 and 4.3. -/
def Model.mass (m : Model) (q : Fin 4 → List Bool) (s : Option Stratum) (e : Observation) : ℝ :=
  locusMean m fun h =>
    let copies := fun j => copiesAt (q j) [] h
    let accept := s.all fun a => decide ((copiesAt a.vertex [] h).length = a.lineages ∧
      ∀ j, (copies j).length = a.counts j)
    if !accept then 0 else
      sampleMean (copies 0) fun a => sampleMean (copies 1) fun b =>
      sampleMean (copies 2) fun c => sampleMean (copies 3) fun d =>
        let chosen := ![a, b, c, d]
        match e with
        | .any => 1
        | .same v i j => if (copiesAt v [] h).any (fun p =>
            p.isPrefixOf (chosen i) && p.isPrefixOf (chosen j)) then 1 else 0
        | .split i j => (geneWeight h chosen fun cs => if DisplaysSplit i j cs then 1 else 0) /
            (geneWeight h chosen fun _ => 1)

/-- The conditional probability is the joint event mass divided by the conditioning mass:
`none` conditions only on survival in all four species; `some s` also fixes `I` and `X`.
It is a probability for a quartet of distinct leaves and positive conditioning mass;
at zero mass Lean returns zero.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §§3 and 4.3. -/
def Model.conditional (m : Model) (q : Fin 4 → List Bool) (s : Option Stratum)
    (e : Observation) : ℝ := m.mass q s e / m.mass q s .any

/-- Worst quartet survival `σ`: the infimum of the all-four-survive probabilities over
ordered choices of four distinct leaves. With at least four species this is a finite,
nonempty minimum. With fewer it is the real infimum of the empty set, zero.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §4.1. -/
def Model.survival (m : Model) : ℝ :=
  sInf {p | ∃ q, m.IsQuartet q ∧ p = m.mass q none .any}

end Biology.Phylogenetics.DLCoal
