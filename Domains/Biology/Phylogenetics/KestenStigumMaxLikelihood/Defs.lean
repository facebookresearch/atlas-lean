/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Tree.WeightedLeafDistance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt

/-!
# Maximum-likelihood phylogeny inference under the Cavender–Farris–Neyman model

Regular phylogenies, the two-state symmetric (Cavender–Farris–Neyman) model of leaf states,
the i.i.d. law of an alignment, reconstruction methods and maximum-likelihood estimators, as
used by Roch and Sly for the sequence-length requirement of maximum likelihood, together with
basic facts about the model.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MeasureTheory
open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

/-- The leaf labels of a rooted subtree. -/
def rtreeLeafset {X : Type*} [DecidableEq X] (t : RTree X) : Finset X :=
  (t.leaves.map Prod.fst).toFinset

/-- The leaf-label sets of a rooted tree and of all its rooted subtrees: the side below the
edge above each subtree. -/
def rtreeClusters {X : Type*} [DecidableEq X] : RTree X → List (Finset X)
  | .leaf x => [{x}]
  | .node _ l _ r => (rtreeLeafset l ∪ rtreeLeafset r) :: (rtreeClusters l ++ rtreeClusters r)

/-- The split set of an unrooted tree `T`: for every leaf-label set `C` in `rtreeClusters` of
`T.left` or of `T.right`, both `C` and its complement `Cᶜ`. -/
def utreeSplitSet {n : ℕ} (T : UTree (Fin n)) : Finset (Finset (Fin n)) :=
  ((rtreeClusters T.left ++ rtreeClusters T.right).flatMap fun C => [C, Cᶜ]).toFinset

/-- List every branch length of a rooted binary tree. -/
def rtreeEdgeLengths {X : Type*} : RTree X → List ℝ
  | .leaf _ => []
  | .node a l b r => a :: b :: (rtreeEdgeLengths l ++ rtreeEdgeLengths r)

/-- List every branch length of an unrooted binary tree, root edge first. -/
def utreeEdgeLengths {X : Type*} (T : UTree X) : List ℝ :=
  T.len :: (rtreeEdgeLengths T.left ++ rtreeEdgeLengths T.right)

/-- A phylogeny on `n` taxa: an unrooted binary tree whose leaf labels are exactly the
elements of `Fin n`, each occurring once. -/
def IsPhylogeny {n : ℕ} (T : UTree (Fin n)) : Prop :=
  T.labels.Nodup ∧ ∀ a : Fin n, a ∈ T.labels

/-- The set `𝕐^{(n)}_{f,g}[Δ]` of regular phylogenies with `n` leaves: binary trees with
`n` labelled leaves whose branch lengths lie in `[f, g]` and are multiples of `Δ`. -/
def regPhylo (f g Δ : ℝ) (n : ℕ) : Set (UTree (Fin n)) :=
  {T | IsPhylogeny T ∧
    ∀ w ∈ utreeEdgeLengths T, f ≤ w ∧ w ≤ g ∧ ∃ m : ℕ, w = (m : ℝ) * Δ}

/-- The Kesten–Stigum threshold `g* = ln √2`. -/
noncomputable def kestenStigumThreshold : ℝ := Real.log (Real.sqrt 2)

/-- Flip probability along an edge of weight `w` under the two-state symmetric
(Cavender–Farris–Neyman) model: `(1 - e^{-w}) / 2`. -/
noncomputable def cfnFlip (w : ℝ) : ℝ := (1 - Real.exp (-w)) / 2

/-- Bernoulli law on `Bool` with `P(true) = p`, clamped to `[0, 1]` outside the source
parameter domain. -/
noncomputable def boolPMF (p : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal (min (max p 0) 1)
    else ENNReal.ofReal (1 - min (max p 0) 1)) (by
    rw [Fintype.univ_bool, Finset.sum_pair (show (true : Bool) ≠ false by decide)]
    change ENNReal.ofReal _ + ENNReal.ofReal _ = 1
    rw [← ENNReal.ofReal_add (le_min (le_max_right _ _) zero_le_one)
      (sub_nonneg.mpr (min_le_right _ _)), add_sub_cancel]
    exact ENNReal.ofReal_eq_one.mpr rfl)

/-- The law of the state at the child end of an edge of weight `w`, given the parent state
`b`: `b` flipped with probability `cfnFlip w = (1 - e^{-w}) / 2`. -/
noncomputable def edgeStep (w : ℝ) (b : Bool) : PMF Bool :=
  (boolPMF (cfnFlip w)).bind fun flip => PMF.pure (b.xor flip)

/-- Given the state `b` at the root of a rooted subtree, the law of its leaf states: a leaf
takes `b`; at a node with children `l` and `r` on edges of weights `a` and `b'`, each child's
state is drawn by `edgeStep` from `b`, and the leaves of `l` and of `r` take their states from
those subtrees' laws, drawn independently. -/
noncomputable def rtreeLeafLaw {X : Type*} [DecidableEq X] (t : RTree X) (b : Bool) :
    PMF (X → Bool) :=
  match t with
  | .leaf _ => PMF.pure fun _ => b
  | .node a l b' r =>
    (edgeStep a b).bind fun bl =>
    (edgeStep b' b).bind fun br =>
    (rtreeLeafLaw l bl).bind fun fl =>
    (rtreeLeafLaw r br).bind fun fr =>
    PMF.pure fun x => if x ∈ l.leaves.map Prod.fst then fl x else fr x

/-- The Cavender–Farris–Neyman leaf-state distribution `𝓓_l[T]`: a uniform state in
`{-1, +1}` (here `Bool`) at the root of `T.left`, and the state at the root of `T.right` drawn
by `edgeStep` across the edge of weight `T.len`; each side's leaves then take their states
from `rtreeLeafLaw`, drawn independently. -/
noncomputable def leafLaw {X : Type*} [DecidableEq X] (T : UTree X) : PMF (X → Bool) :=
  (boolPMF (1 / 2)).bind fun bl =>
  (edgeStep T.len bl).bind fun br =>
  (rtreeLeafLaw T.left bl).bind fun fl =>
  (rtreeLeafLaw T.right br).bind fun fr =>
  PMF.pure fun x => if x ∈ T.left.leaves.map Prod.fst then fl x else fr x

/-- The i.i.d. law of a `k`-site alignment: the `k`-fold product of `𝓓_l[T]`. -/
noncomputable def datasetLaw {n : ℕ} (T : UTree (Fin n)) (k : ℕ) :
    Measure (Fin k → (Fin n → Bool)) :=
  Measure.pi fun _ : Fin k => (leafLaw T).toMeasure

/-- A phylogenetic reconstruction method: for each leaf count `n` and sequence length `k`,
a map from alignments to leaf-labelled topologies, recorded as split sets. -/
abbrev ReconMethod : Type :=
  ∀ (n k : ℕ), (Fin k → (Fin n → Bool)) → Finset (Finset (Fin n))

/-- Success probability of `Ψ` on `T` with `k` sites: the dataset law of outputting the
leaf-labelled topology (split set) of `T`. -/
noncomputable def successProb {n : ℕ} (Ψ : ReconMethod) (T : UTree (Fin n)) (k : ℕ) : ℝ :=
  (datasetLaw T k).real {data | Ψ n k data = utreeSplitSet T}

/-- `Ψ` solves the phylogenetic reconstruction problem on `𝕐_{f,g}[Δ]` with `k` sites at
leaf count `n`: every regular phylogeny is reconstructed with probability at least `1 - δ`
(Definition 2.4 of the source). -/
def SolvesWith (Ψ : ReconMethod) (f g Δ δ : ℝ) (n k : ℕ) : Prop :=
  ∀ T ∈ regPhylo f g Δ n, successProb Ψ T k ≥ 1 - δ

/-- The negative log-likelihood `ℒ_T(data) = -∑ᵢ log P_T(data i)` of an alignment, with
`P_T = leafLaw T` and `log 0 = 0` (the source's (2)). -/
noncomputable def negLogLik {n k : ℕ} (T : UTree (Fin n))
    (data : Fin k → (Fin n → Bool)) : ℝ :=
  -∑ i, Real.log ((leafLaw T) (data i)).toReal

/-- A maximum-likelihood estimator over `𝕐^{(n)}_{f,g}[Δ]` at leaf counts `2 ≤ n`: it
outputs the split set of a minimizer of the negative log-likelihood, breaking ties
arbitrarily, and is unconstrained below two leaves. -/
def IsMaxLikelihood (Ψ : ReconMethod) (f g Δ : ℝ) : Prop :=
  ∀ (n k : ℕ) (data : Fin k → (Fin n → Bool)), 2 ≤ n →
    ∃ T ∈ regPhylo f g Δ n, Ψ n k data = utreeSplitSet T ∧
      ∀ T' ∈ regPhylo f g Δ n, negLogLik T data ≤ negLogLik T' data

/-! ### Basic facts about the edge law -/

/- The flip probability of an edge of positive weight is positive. -/
theorem cfnFlip_pos {w : ℝ} (hw : 0 < w) : 0 < cfnFlip w := by
  unfold cfnFlip
  have : Real.exp (-w) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/- The flip probability is below one half. -/
theorem cfnFlip_lt_half (w : ℝ) : cfnFlip w < 1 / 2 := by
  unfold cfnFlip
  have := Real.exp_pos (-w)
  linarith

/- On `[0, 1]`, `boolPMF p` gives `true` probability `p` and `false` probability `1 - p`. -/
theorem boolPMF_apply {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    boolPMF p b = ENNReal.ofReal (if b then p else 1 - p) := by
  have hc : min (max p 0) 1 = p := by rw [max_eq_left hp0, min_eq_left hp1]
  cases b <;> simp [boolPMF, PMF.ofFintype_apply, hc]

/- For a nonnegative weight `w`, the edge law sends the parent state `b` to `b` with
probability `1 - cfnFlip w` and to `!b` with probability `cfnFlip w`. -/
theorem edgeStep_apply {w : ℝ} (hw : 0 ≤ w) (b c : Bool) :
    edgeStep w b c = ENNReal.ofReal (if c = b then 1 - cfnFlip w else cfnFlip w) := by
  have h0 : 0 ≤ cfnFlip w := by
    unfold cfnFlip
    have : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h1 : cfnFlip w ≤ 1 := (cfnFlip_lt_half w).le.trans (by norm_num)
  rw [edgeStep, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.pure_apply, PMF.pure_apply,
    boolPMF_apply h0 h1, boolPMF_apply h0 h1]
  cases b <;> cases c <;> simp

/- Under an edge of positive weight, every transition has positive probability. -/
theorem edgeStep_pos {w : ℝ} (hw : 0 < w) (b c : Bool) : 0 < edgeStep w b c := by
  rw [edgeStep_apply hw.le]
  split_ifs
  · simpa using cfnFlip_lt_half w |>.trans (by norm_num : (1 : ℝ) / 2 < 1)
  · simpa using cfnFlip_pos hw

/-! ### Every leaf pattern has positive probability -/

private theorem bind_toOuterMeasure_pos {α β : Type*} {p : PMF α} {f : α → PMF β} {S : Set β}
    (a : α) (ha : 0 < p a) (h : 0 < (f a).toOuterMeasure S) :
    0 < (p.bind f).toOuterMeasure S := by
  rw [PMF.toOuterMeasure_bind_apply]
  exact lt_of_lt_of_le (ENNReal.mul_pos ha.ne' h.ne')
    (le_tsum (fun a => p a * (f a).toOuterMeasure S) a)

private theorem pure_toOuterMeasure_pos {α : Type*} {a : α} {S : Set α} (h : a ∈ S) :
    0 < (PMF.pure a).toOuterMeasure S := by
  simp [PMF.toOuterMeasure_pure_apply, h]

private theorem exists_mem_pos_of_toOuterMeasure_pos {α : Type*} {p : PMF α} {S : Set α}
    (h : 0 < p.toOuterMeasure S) : ∃ a ∈ S, 0 < p a := by
  by_contra hne
  push Not at hne
  rw [PMF.toOuterMeasure_apply] at h
  refine h.ne' (tsum_eq_zero_iff.mpr fun a => ?_)
  by_cases ha : a ∈ S
  · simp [Set.indicator_of_mem ha, le_antisymm (hne a ha) zero_le]
  · simp [Set.indicator_of_notMem ha]

/- For a rooted tree all of whose branch lengths are positive, every assignment `s` of states
to its leaves has positive probability for some state at its root: the leaf states agree with
`s` on every leaf label of the tree with positive probability. -/
theorem exists_rtreeLeafLaw_pos {X : Type*} [DecidableEq X] (t : RTree X)
    (ht : ∀ w ∈ rtreeEdgeLengths t, 0 < w) (s : X → Bool) :
    ∃ c, 0 < (rtreeLeafLaw t c).toOuterMeasure
      {s' | ∀ x ∈ t.leaves.map Prod.fst, s' x = s x} := by
  induction t generalizing s with
  | leaf x =>
    refine ⟨s x, ?_⟩
    have hmem : (fun _ : X => s x) ∈ {s' : X → Bool | ∀ y ∈ (RTree.leaf x).leaves.map Prod.fst,
        s' y = s y} := by
      simp [RTree.leaves]
    exact pure_toOuterMeasure_pos hmem
  | node a l b r ihl ihr =>
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at ht
    have ha : 0 < a := ht a (Or.inl rfl)
    have hb : 0 < b := ht b (Or.inr (Or.inl rfl))
    obtain ⟨cl, hcl⟩ := ihl (fun w hw => ht w (Or.inr (Or.inr (Or.inl hw)))) s
    obtain ⟨cr, hcr⟩ := ihr (fun w hw => ht w (Or.inr (Or.inr (Or.inr hw)))) s
    obtain ⟨fl, hfl, hflp⟩ := exists_mem_pos_of_toOuterMeasure_pos hcl
    obtain ⟨fr, hfr, hfrp⟩ := exists_mem_pos_of_toOuterMeasure_pos hcr
    refine ⟨true, ?_⟩
    rw [rtreeLeafLaw]
    refine bind_toOuterMeasure_pos cl (edgeStep_pos ha _ _) ?_
    refine bind_toOuterMeasure_pos cr (edgeStep_pos hb _ _) ?_
    refine bind_toOuterMeasure_pos fl hflp ?_
    refine bind_toOuterMeasure_pos fr hfrp ?_
    refine pure_toOuterMeasure_pos ?_
    · intro x hx
      simp only [RTree.leaves, List.map_append, List.map_map, List.mem_append] at hx
      have hl : x ∈ l.leaves.map Prod.fst → fl x = s x := hfl x
      have hr : x ∈ r.leaves.map Prod.fst → fr x = s x := hfr x
      by_cases hxl : x ∈ l.leaves.map Prod.fst
      · simp [hxl, hl hxl]
      · simp only [hxl, ite_false]
        refine hr ?_
        rcases hx with hx | hx
        · exact absurd (by simpa [Function.comp_def] using hx) hxl
        · simpa [Function.comp_def] using hx

/- **Every leaf pattern of a phylogeny has positive probability.** For a phylogeny `T` on
`n` taxa all of whose branch lengths are positive, every assignment `s` of states to the `n`
taxa has positive probability under the Cavender–Farris–Neyman leaf law `leafLaw T`. -/
theorem leafLaw_pos {n : ℕ} {T : UTree (Fin n)} (hT : IsPhylogeny T)
    (hlen : ∀ w ∈ utreeEdgeLengths T, 0 < w) (s : Fin n → Bool) : 0 < leafLaw T s := by
  simp only [utreeEdgeLengths, List.mem_cons, List.mem_append] at hlen
  have h0 : 0 < T.len := hlen _ (Or.inl rfl)
  obtain ⟨cl, hcl⟩ := exists_rtreeLeafLaw_pos T.left (fun w hw => hlen w (Or.inr (Or.inl hw))) s
  obtain ⟨cr, hcr⟩ :=
    exists_rtreeLeafLaw_pos T.right (fun w hw => hlen w (Or.inr (Or.inr hw))) s
  obtain ⟨fl, hfl, hflp⟩ := exists_mem_pos_of_toOuterMeasure_pos hcl
  obtain ⟨fr, hfr, hfrp⟩ := exists_mem_pos_of_toOuterMeasure_pos hcr
  have hmass : 0 < (leafLaw T).toOuterMeasure {s} := by
    rw [leafLaw]
    refine bind_toOuterMeasure_pos cl ?_ ?_
    · rw [boolPMF_apply (by norm_num) (by norm_num)]
      cases cl <;> norm_num
    refine bind_toOuterMeasure_pos cr (edgeStep_pos h0 _ _) ?_
    refine bind_toOuterMeasure_pos fl hflp ?_
    refine bind_toOuterMeasure_pos fr hfrp ?_
    refine pure_toOuterMeasure_pos ?_
    · funext x
      have hx := hT.2 x
      simp only [UTree.labels, List.mem_append] at hx
      by_cases hxl : x ∈ T.left.leaves.map Prod.fst
      · simp [hxl, hfl x hxl]
      · simp only [hxl, ite_false]
        exact hfr x (hx.resolve_left hxl)
  simpa [PMF.toOuterMeasure_apply_singleton] using hmass

/-! ### Expectations and the correlation of two leaves -/

/-- **Spin of a state.** The spin `±1` of a state: `1` for `true` and `-1` for `false`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- **Expectation under a probability mass function.** The expectation `∑ₐ p(a) f(a)` of a real
function under a probability mass function on a finite type. -/
noncomputable def pmfExp {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a, (p a).toReal * f a

section Expectation

variable {α β : Type*} [Fintype α] [Fintype β]

theorem sum_toReal_pmf (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), h, ENNReal.toReal_one]

theorem pmfExp_pure (a : α) (f : α → ℝ) : pmfExp (PMF.pure a) f = f a := by
  classical
  simp [pmfExp, PMF.pure_apply, apply_ite ENNReal.toReal, ite_mul, Finset.sum_ite_eq']

theorem pmfExp_const (p : PMF α) (c : ℝ) : pmfExp p (fun _ => c) = c := by
  simp [pmfExp, ← Finset.sum_mul, sum_toReal_pmf]

theorem pmfExp_bind (p : PMF α) (g : α → PMF β) (f : β → ℝ) :
    pmfExp (p.bind g) f = ∑ a, (p a).toReal * pmfExp (g a) f := by
  simp only [pmfExp, PMF.bind_apply, tsum_fintype]
  have h : ∀ b, (∑ a, p a * g a b).toReal = ∑ a, (p a).toReal * (g a b).toReal := by
    intro b
    rw [ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a) ((g a).apply_ne_top b)]
    simp [ENNReal.toReal_mul]
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Expectation

/- Under an edge of nonnegative weight `w`, the expected spin of the child state is
`e^{-w}` times the spin of the parent state `c`. -/
theorem pmfExp_edgeStep_spin {w : ℝ} (hw : 0 ≤ w) (c : Bool) :
    pmfExp (edgeStep w c) spin = spin c * Real.exp (-w) := by
  have h0 : 0 ≤ cfnFlip w := by
    unfold cfnFlip
    have : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h1 : cfnFlip w ≤ 1 := (cfnFlip_lt_half w).le.trans (by norm_num)
  have h2 : 0 ≤ 1 - cfnFlip w := by linarith
  simp only [pmfExp, Fintype.sum_bool, edgeStep_apply hw]
  cases c <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h2] <;> simp [spin, cfnFlip] <;> ring

theorem leaves_node_map_fst {X : Type*} (a : ℝ) (l : RTree X) (b : ℝ) (r : RTree X) :
    (RTree.node a l b r).leaves.map Prod.fst = l.leaves.map Prod.fst ++ r.leaves.map Prod.fst := by
  simp [RTree.leaves, Function.comp_def]

/- Collapse an inner sum whose summand does not depend on the summation variable. -/
private theorem sum_toReal_mul_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    ∑ a, (p a).toReal * c = c := by
  rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]

/- **Expected spin of a leaf.** In a rooted tree with nonnegative branch lengths and distinct
leaf labels, with root state `c`, the expected spin at the leaf labelled `x`, at distance `d`
from the root, is `spin c * e^{-d}`. -/
theorem pmfExp_rtreeLeafLaw_spin {X : Type*} [Fintype X] [DecidableEq X] (t : RTree X)
    (ht : ∀ w ∈ rtreeEdgeLengths t, 0 ≤ w) (hnd : (t.leaves.map Prod.fst).Nodup) {x : X} {d : ℝ}
    {k : ℕ} (hx : (x, d, k) ∈ t.leaves) (c : Bool) :
    pmfExp (rtreeLeafLaw t c) (fun s => spin (s x)) = spin c * Real.exp (-d) := by
  induction t generalizing x d k c with
  | leaf y =>
    simp only [RTree.leaves, List.mem_singleton, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    simp [rtreeLeafLaw, pmfExp_pure]
  | node a l b r ihl ihr =>
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at ht
    have ha : 0 ≤ a := ht a (Or.inl rfl)
    have hb : 0 ≤ b := ht b (Or.inr (Or.inl rfl))
    have htl : ∀ w ∈ rtreeEdgeLengths l, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inl hw)))
    have htr : ∀ w ∈ rtreeEdgeLengths r, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inr hw)))
    rw [leaves_node_map_fst, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    simp only [RTree.leaves, List.mem_append, List.mem_map, Prod.mk.injEq] at hx
    simp only [rtreeLeafLaw, pmfExp_bind, pmfExp_pure]
    rcases hx with ⟨⟨x', d', k'⟩, hmem, rfl, rfl, rfl⟩ | ⟨⟨x', d', k'⟩, hmem, rfl, rfl, rfl⟩
    · have hxl : x' ∈ l.leaves.map Prod.fst := List.mem_map.mpr ⟨_, hmem, rfl⟩
      simp only [hxl, ite_true, sum_toReal_mul_const]
      have hIH := fun bl => ihl htl hndl hmem bl
      simp only [pmfExp] at hIH
      simp only [hIH]
      have he := pmfExp_edgeStep_spin ha c
      simp only [pmfExp] at he
      rw [show ∑ bl, (edgeStep a c bl).toReal * (spin bl * Real.exp (-d')) =
          (∑ bl, (edgeStep a c bl).toReal * spin bl) * Real.exp (-d') by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, he,
        neg_add, Real.exp_add]
      ring
    · have hxr : x' ∈ r.leaves.map Prod.fst := List.mem_map.mpr ⟨_, hmem, rfl⟩
      have hxl : x' ∉ l.leaves.map Prod.fst := fun h => hdisj _ h _ hxr rfl
      simp only [hxl, ite_false]
      have hIH := fun br => ihr htr hndr hmem br
      simp only [pmfExp] at hIH
      simp only [hIH, sum_toReal_mul_const]
      have he := pmfExp_edgeStep_spin hb c
      simp only [pmfExp] at he
      rw [show ∑ br, (edgeStep b c br).toReal * (spin br * Real.exp (-d')) =
          (∑ br, (edgeStep b c br).toReal * spin br) * Real.exp (-d') by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, he,
        neg_add, Real.exp_add]
      ring

private theorem sum_toReal_mul_mul_left {α : Type*} [Fintype α] (p : PMF α) (A : ℝ) (g : α → ℝ) :
    ∑ a, (p a).toReal * (A * g a) = A * ∑ a, (p a).toReal * g a := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private theorem sum_toReal_mul_mul_right {α : Type*} [Fintype α] (p : PMF α) (g : α → ℝ) (B : ℝ) :
    ∑ a, (p a).toReal * (g a * B) = (∑ a, (p a).toReal * g a) * B := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem spin_mul_self (c : Bool) : spin c * spin c = 1 := by
  cases c <;> simp [spin]

/- Both labels of a pair of leaves of a rooted tree are leaf labels of the tree. -/
theorem mem_leaves_of_mem_pairs {X : Type*} {t : RTree X} {x y : X} {d : ℝ} {k : ℕ}
    (hp : (x, y, d, k) ∈ t.pairs) :
    x ∈ t.leaves.map Prod.fst ∧ y ∈ t.leaves.map Prod.fst := by
  induction t with
  | leaf _ => simp [RTree.pairs] at hp
  | node a l b r ihl ihr =>
    rw [leaves_node_map_fst]
    simp only [RTree.pairs, List.mem_append, List.mem_flatMap, List.mem_map,
      Prod.mk.injEq] at hp
    rcases hp with (hp | hp) | ⟨⟨x', d', k'⟩, hx, ⟨y', d'', k''⟩, hy, rfl, rfl, -, -⟩
    · exact ⟨List.mem_append_left _ (ihl hp).1, List.mem_append_left _ (ihl hp).2⟩
    · exact ⟨List.mem_append_right _ (ihr hp).1, List.mem_append_right _ (ihr hp).2⟩
    · exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_, hx, rfl⟩),
        List.mem_append_right _ (List.mem_map.mpr ⟨_, hy, rfl⟩)⟩

/- **Correlation of two leaves in a rooted tree.** In a rooted tree with nonnegative branch
lengths and distinct leaf labels, whatever the root state, the expected product of the spins
at two leaves joined by a path of length `d` is `e^{-d}`. -/
theorem pmfExp_rtreeLeafLaw_spin_mul {X : Type*} [Fintype X] [DecidableEq X] (t : RTree X)
    (ht : ∀ w ∈ rtreeEdgeLengths t, 0 ≤ w) (hnd : (t.leaves.map Prod.fst).Nodup) {x y : X}
    {d : ℝ} {k : ℕ} (hp : (x, y, d, k) ∈ t.pairs) (c : Bool) :
    pmfExp (rtreeLeafLaw t c) (fun s => spin (s x) * spin (s y)) = Real.exp (-d) := by
  induction t generalizing x y d k c with
  | leaf _ => simp [RTree.pairs] at hp
  | node a l b r ihl ihr =>
    have ht' := ht
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at ht'
    have ha : 0 ≤ a := ht' a (Or.inl rfl)
    have hb : 0 ≤ b := ht' b (Or.inr (Or.inl rfl))
    have htl : ∀ w ∈ rtreeEdgeLengths l, 0 ≤ w :=
      fun w hw => ht' w (Or.inr (Or.inr (Or.inl hw)))
    have htr : ∀ w ∈ rtreeEdgeLengths r, 0 ≤ w :=
      fun w hw => ht' w (Or.inr (Or.inr (Or.inr hw)))
    have hnd' := hnd
    rw [leaves_node_map_fst, List.nodup_append] at hnd'
    obtain ⟨hndl, hndr, hdisj⟩ := hnd'
    simp only [RTree.pairs, List.mem_append, List.mem_flatMap, List.mem_map,
      Prod.mk.injEq] at hp
    simp only [rtreeLeafLaw, pmfExp_bind, pmfExp_pure]
    rcases hp with (hp | hp) | ⟨⟨x', dl, kl⟩, hx, ⟨y', dr, kr⟩, hy, rfl, rfl, rfl, -⟩
    · obtain ⟨hxl, hyl⟩ := mem_leaves_of_mem_pairs hp
      simp only [hxl, hyl, ite_true, sum_toReal_mul_const]
      have hIH := fun bl => ihl htl hndl hp bl
      simp only [pmfExp] at hIH
      simp only [hIH, sum_toReal_mul_const]
    · obtain ⟨hxr, hyr⟩ := mem_leaves_of_mem_pairs hp
      have hxl : x ∉ l.leaves.map Prod.fst := fun h => hdisj _ h _ hxr rfl
      have hyl : y ∉ l.leaves.map Prod.fst := fun h => hdisj _ h _ hyr rfl
      simp only [hxl, hyl, ite_false]
      have hIH := fun br => ihr htr hndr hp br
      simp only [pmfExp] at hIH
      simp only [hIH, sum_toReal_mul_const]
    · have hxl : x' ∈ l.leaves.map Prod.fst := List.mem_map.mpr ⟨_, hx, rfl⟩
      have hyr : y' ∈ r.leaves.map Prod.fst := List.mem_map.mpr ⟨_, hy, rfl⟩
      have hyl : y' ∉ l.leaves.map Prod.fst := fun h => hdisj _ h _ hyr rfl
      simp only [hxl, hyl, ite_true, ite_false]
      have hR := fun br => pmfExp_rtreeLeafLaw_spin r htr hndr hy br
      have hL := fun bl => pmfExp_rtreeLeafLaw_spin l htl hndl hx bl
      have hA := pmfExp_edgeStep_spin ha c
      have hB := pmfExp_edgeStep_spin hb c
      simp only [pmfExp] at hR hL hA hB
      simp only [sum_toReal_mul_mul_left, hR, sum_toReal_mul_mul_right, hL]
      rw [hA, hB]
      have hs := spin_mul_self c
      rw [show -(dl + a + b + dr) = -a + -dl + -b + -dr by ring, Real.exp_add, Real.exp_add,
        Real.exp_add]
      linear_combination (Real.exp (-a) * Real.exp (-dl) * Real.exp (-b) * Real.exp (-dr)) * hs

/- **Correlation of two leaves of an unrooted tree.** For an unrooted tree with nonnegative
branch lengths and distinct leaf labels, the expected product of the spins at two leaves
joined by a path of length `d` under the Cavender–Farris–Neyman leaf law is `e^{-d}`. -/
theorem pmfExp_leafLaw_spin_mul {X : Type*} [Fintype X] [DecidableEq X] (T : UTree X)
    (hlen : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (hnd : T.labels.Nodup) {x y : X} {d : ℝ} {k : ℕ}
    (hp : (x, y, d, k) ∈ T.pairs) :
    pmfExp (leafLaw T) (fun s => spin (s x) * spin (s y)) = Real.exp (-d) := by
  simp only [utreeEdgeLengths, List.mem_cons, List.mem_append] at hlen
  have h0 : 0 ≤ T.len := hlen _ (Or.inl rfl)
  have htl : ∀ w ∈ rtreeEdgeLengths T.left, 0 ≤ w := fun w hw => hlen w (Or.inr (Or.inl hw))
  have htr : ∀ w ∈ rtreeEdgeLengths T.right, 0 ≤ w := fun w hw => hlen w (Or.inr (Or.inr hw))
  rw [UTree.labels, List.nodup_append] at hnd
  obtain ⟨hndl, hndr, hdisj⟩ := hnd
  simp only [UTree.pairs, List.mem_append, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hp
  simp only [leafLaw, pmfExp_bind, pmfExp_pure]
  rcases hp with (hp | hp) | ⟨⟨x', dl, kl⟩, hx, ⟨y', dr, kr⟩, hy, rfl, rfl, rfl, -⟩
  · obtain ⟨hxl, hyl⟩ := mem_leaves_of_mem_pairs hp
    simp only [hxl, hyl, ite_true, sum_toReal_mul_const]
    have hIH := fun bl => pmfExp_rtreeLeafLaw_spin_mul T.left htl hndl hp bl
    simp only [pmfExp] at hIH
    simp only [hIH, sum_toReal_mul_const]
  · obtain ⟨hxr, hyr⟩ := mem_leaves_of_mem_pairs hp
    have hxl : x ∉ T.left.leaves.map Prod.fst := fun h => hdisj _ h _ hxr rfl
    have hyl : y ∉ T.left.leaves.map Prod.fst := fun h => hdisj _ h _ hyr rfl
    simp only [hxl, hyl, ite_false]
    have hIH := fun br => pmfExp_rtreeLeafLaw_spin_mul T.right htr hndr hp br
    simp only [pmfExp] at hIH
    simp only [hIH, sum_toReal_mul_const]
  · have hxl : x' ∈ T.left.leaves.map Prod.fst := List.mem_map.mpr ⟨_, hx, rfl⟩
    have hyr : y' ∈ T.right.leaves.map Prod.fst := List.mem_map.mpr ⟨_, hy, rfl⟩
    have hyl : y' ∉ T.left.leaves.map Prod.fst := fun h => hdisj _ h _ hyr rfl
    simp only [hxl, hyl, ite_true, ite_false]
    have hR := fun br => pmfExp_rtreeLeafLaw_spin T.right htr hndr hy br
    have hL := fun bl => pmfExp_rtreeLeafLaw_spin T.left htl hndl hx bl
    have hE := fun bl => pmfExp_edgeStep_spin h0 bl
    simp only [pmfExp] at hR hL hE
    simp only [sum_toReal_mul_mul_left, hR, sum_toReal_mul_mul_right, hL, hE]
    have hterm : ∀ bl : Bool, spin bl * Real.exp (-dl) * (spin bl * Real.exp (-T.len) *
        Real.exp (-dr)) = Real.exp (-(dl + T.len + dr)) := by
      intro bl
      have hs := spin_mul_self bl
      rw [show -(dl + T.len + dr) = -dl + -T.len + -dr by ring, Real.exp_add, Real.exp_add]
      linear_combination (Real.exp (-dl) * Real.exp (-T.len) * Real.exp (-dr)) * hs
    simp only [hterm, sum_toReal_mul_const]

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
