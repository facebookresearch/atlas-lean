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
public import Mathlib.Data.Fin.VecNotation

/-!
# Quartet observations under duplication, loss and bounded coalescence

The species tree is planted; vertices (including the first split) are named by their paths
from the first split. A zero-length stem gives the convention of starting at that split.
The forward recursion records *all* copies crossing species vertices, even ones with no
extant descendants. Before the backward coalescent, extinct subtrees are pruned and unary
forks contracted; only duplications with surviving offspring on both sides mark daughters.
Conditioning is separate for each observed locus tree, not on the joint law of both trees. Unselected copies carry empty sets of quartet labels,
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

/-- Addresses of all vertices, or just leaves when `tipsOnly` is true, in a rooted binary tree.
The root has empty address and the children append `false` and `true`.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §2.1 (address representation here). -/
def positions (tipsOnly : Bool) : PlaneTree Unit → List (List Bool)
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

/-- The ordered quartet displays `AB|CD` if the subtree rooted at the ancestor of one pair
contains neither member of the other pair. Equivalently an edge separates the pairs.
For the quartet interpretation the four addresses are distinct leaves.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §3 (restriction to a quartet). -/
def displaysABCD (q : Fin 4 → List Bool) : Bool :=
  let ab := ancestor (q 0) (q 1)
  let cd := ancestor (q 2) (q 3)
  (!ab.isPrefixOf (q 2) && !ab.isPrefixOf (q 3)) || (!cd.isPrefixOf (q 0) && !cd.isPrefixOf (q 1))

/-- Root-to-vertex distance is the sum of incoming edge lengths over every prefix of `v`.
For the distance interpretation, `v` is a vertex of the tree.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §4.1, proof of Lemma 14. -/
def distance (m : Model) (v : List Bool) : ℝ :=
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

/-- The maximum of the one-founder Kendall marginal means at the species-vertex distances
and the initial count one. Each mean is the sum of `n` times the fixed-time probability of
`n` copies. This is the marginal formula for `α`, not an identification of those marginals
with counts integrated over the joint finite-history construction.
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

/-- For a tree with nonnegative edge lengths and nonnegative per-copy rates `λ, μ`, the
maximum of the one-founder Kendall marginal means at the vertex distances is at most
`max 1 (exp ((λ - μ) * Δ))`. For equal rates, each marginal mean is one.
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
  · refine le_trans ?_ (le_max_right ..)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_foldMax 0 (List.mem_map.mpr ⟨v, hv, rfl⟩)) h)
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hd)).trans
      (le_max_left ..)

/-- Two independent draws proportional to lineage counts collide with probability `∑ Nⱼ²/J² ≥ 1/I`.
The counts `Nⱼ` are natural numbers on `Fin I`; individual counts may be zero.
The total `J` is strictly positive (hence `I ≥ 1`). This precedes conditional expectation.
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

/-- Single-founder survival at time `t` is at least `exp ((b - d) t) (1 - b/d)`.
The duplication rate satisfies `0 ≤ b`.
The loss rate satisfies `b < d`.
Elapsed time satisfies `0 ≤ t`.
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
    E * (1 - b / d) = (d - b) * E / d := by field_simp
    _ ≤ (d - b) * E / (d - b * E) :=
      div_le_div_of_nonneg_left hnum hdE (by nlinarith [mul_nonneg hb hE])
    _ = (b - d) * E / (b * E - d) := by
      rw [← neg_div_neg_eq ((b - d) * E) (b * E - d)]
      congr 1 <;> ring

/-- Single-founder survival at time `t` is at least `1 - d/b`, including pure birth.
The loss rate satisfies `0 ≤ d`.
The duplication rate satisfies `d < b`.
Elapsed time satisfies `0 ≤ t`.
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

/-- The inverse third moment of the ancestral count is at least the inverse cube of its mean.
`P` is a probability measure on a measurable space (here, the survival-conditioned law).
`I` is real-valued and integrable under `P`.
`I ≥ 1` holds almost surely. No upper bound on the count is needed.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §4.3, Lemma 17, equation (19). -/
theorem inverseCube_mean_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {I : Ω → ℝ} (hI : Integrable I P) (hpos : ∀ᵐ w ∂P, 1 ≤ I w) :
    1 / (∫ w, I w ∂P) ^ 3 ≤ ∫ w, 1 / (I w) ^ 3 ∂P := by
  let M := ∫ w, I w ∂P
  have hM1 : 1 ≤ M := by simpa [M] using integral_mono_ae (integrable_const (1 : ℝ)) hI hpos
  have hM : 0 < M := by linarith
  have hInv : Integrable (fun w => 1 / (I w) ^ 3) P := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact aestronglyMeasurable_const.div₀ (hI.aestronglyMeasurable.pow 3)
    · filter_upwards [hpos] with w hw
      have hw' : 0 < I w := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (div_le_one (pow_pos hw' 3)).mpr (one_le_pow₀ hw)
  have hInt := (integrable_const (μ := P) (4 * M)).sub (hI.const_mul 3)
  calc
    1 / M ^ 3 = (4 * M - 3 * M) / M ^ 4 := by field_simp; ring
    _ = ∫ w, (4 * M - 3 * I w) / M ^ 4 ∂P := by
      rw [integral_div, integral_sub (integrable_const _) (hI.const_mul _), integral_const_mul 3 I]
      simp [M]
    _ ≤ _ := by
      apply integral_mono_ae (hInt.div_const _) hInv
      filter_upwards [hpos] with w hw
      have hx : 0 < I w := by linarith
      change (4 * M - 3 * I w) / M ^ 4 ≤ 1 / (I w) ^ 3
      apply (div_le_div_iff₀ (pow_pos hM 4) (pow_pos hx 3)).mpr
      nlinarith only [mul_nonneg (sq_nonneg (I w - M))
        (show 0 ≤ 3 * I w ^ 2 + 2 * M * I w + M ^ 2 by positivity)]

/-- A single-founder locus history ends in a loss, an extant species tip, or a fork after
elapsed time `t`. A species-labeled fork is a speciation. At an unlabeled duplication fork,
the first child is the daughter; this orders the two independent, exchangeable offspring.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §2.1. -/
inductive Locus where
  | lost
  | tip (species : List Bool)
  | fork (time : ℝ) (species : Option (List Bool)) (left right : Locus)

/-- The one-copy forward integral, restricted to histories of height at most `k`.
With remaining branch time `t ≥ 0`, no event has weight `exp (-(λ+μ)t)`. At time `u < t`
the density of a loss or duplication is `μ` or `λ` times `exp (-(λ+μ)u)`. At a duplication
two copies evolve independently along the remaining branch; at a speciation one enters each
child. An unfinished history has zero weight rather than being treated as a lost copy.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §2.1 (first-event integral). -/
def forward (m : Model) : ℕ → PlaneTree Unit → List Bool → ℝ →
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

/-- Starting with one copy on the stem, take the supremum of finite-height integrals of
the positive part of `g`, then convert to real. This gives the expectation for a nonnegative
observable of finite mean; negative values are clipped and an infinite integral converts to zero.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §2.1 (finite-history representation). -/
def locusMean (m : Model) (g : Locus → ℝ) : ℝ :=
  (⨆ k, forward m k m.shape [] (m.edge []) (fun h => ENNReal.ofReal (g h))).toReal

/-- The locus addresses of all visits to species vertex `v` in a history entered at locus
address `p`: match a tip or speciation labeled `v`, and concatenate the visits in its children.
A lost copy gives no tip; a copy crossing `v` before extinction still counts there.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §§3.1–3.2, definition of `I`. -/
def copiesAt (v p : List Bool) : Locus → List (List Bool)
  | .lost => []
  | .tip w => if v = w then [p] else []
  | .fork _ s l r => (if s = some v then [p] else []) ++
      copiesAt v (p ++ [false]) l ++ copiesAt v (p ++ [true]) r

/-- A raw locus subtree has a surviving copy exactly when it contains an extant tip.
A loss has none, and a fork survives when either child survives.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §2.1, observed locus tree. -/
def Locus.survives : Locus → Bool
  | .lost => false
  | .tip _ => true
  | .fork _ _ l r => l.survives || r.survives

/-- Unnormalized Kingman expectation on the observed locus tree. Prune subtrees without an
extant tip and contract unary forks, adding their times to the surviving edge. Only an
observed duplication (both children survive) marks its first outgoing edge as a daughter.
`edge = some (u, bounded)` carries the already contracted length `u` and the daughter mark
from the last observed fork; `none` denotes the root population. Raw addresses `p` are
preserved when descending through a contraction, so sampled-copy labels still match.
The continuation consumes the exit count, its lineage blocks, and the clades formed below.
For the probability interpretation the times are nonnegative.
The chosen quartet addresses specify extant copies.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §2.1, locus and gene trees. -/
def coal (chosen : Fin 4 → List Bool) (p : List Bool) (edge : Option (ℝ × Bool)) :
    Locus → (ℕ → List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ) → ℝ
  | .lost, k => k 0 [] ∅
  | .tip _, k =>
    let b := Finset.univ.filter fun j => chosen j = p
    k 1 [b] {b}
  | .fork t s l r, k =>
    let through := edge.map fun (u, bounded) => (u + t, bounded)
    if !l.survives then coal chosen (p ++ [true]) through r k
    else if !r.survives then coal chosen (p ++ [false]) through l k
    else
      coal chosen (p ++ [false]) (some (0, s.isNone)) l fun ml bl al =>
      coal chosen (p ++ [true]) (some (0, false)) r fun mr br ar =>
        match edge with
        | none => k (ml + mr) (bl ++ br) (al ∪ ar)
        | some (u, bounded) => branchStep (u + t) (ml + mr) (bl ++ br) (al ∪ ar) fun j bs cs =>
            if bounded && decide (1 < j) then 0 else k j bs cs

/-- The Kingman weight of a quartet-clade observable jointly with the observed daughter
constraints. Prune the fixed locus history before running the coalescent, then finish
all remaining root mergers by random joining.
For probability weights the history has nonnegative edge times.
The four chosen addresses specify extant copies in the raw history.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §2.1. -/
def geneWeight (h : Locus) (chosen : Fin 4 → List Bool)
    (event : Finset (Finset (Fin 4)) → ℝ) : ℝ :=
  coal chosen [] none h fun m bs cs =>
    ∫ hist, event (cs ∪ cladesAlong bs hist (m - 1)) ∂randomJoining m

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

/-- The mean of `g` under uniform selection from a nonempty list of extant copy addresses:
sum over the list divided by its length. The empty list gives zero, encoding no sample.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §3. -/
def sampleMean (xs : List (List Bool)) (g : List Bool → ℝ) : ℝ :=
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
