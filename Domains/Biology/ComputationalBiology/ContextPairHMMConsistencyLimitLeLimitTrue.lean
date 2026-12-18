/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.HMM.ContextPairHMM
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Subadditive
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The limit is largest at the true parameter

Finite path sums give the expected criterion and a tilted likelihood comparison.
The concatenation inequality yields convergence of the normalized expectations.

## References

* A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Theorem, part ii).
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted

open MeasureTheory Filter Topology
open Cslib.Algorithms.Lean Cslib.Bioinformatics.HMM Cslib.Bioinformatics.HMM.ContextPairHMM

variable {α : Type*}

/-- The parameter set `Θ₀` of the source: the rows of `π` and the laws of `θ` have total mass
`1` (`Param.IsStochastic`), `θ` satisfies the identifiability conditions (i)–(iii)
(`Param.Identifiable`), and all coordinates of `θ` are positive (`Param.Pos`). -/
def InThetaZero [Fintype α] (θ : Param α) : Prop :=
  θ.IsStochastic ∧ θ.Identifiable ∧ θ.Pos

/-- **The law of the observed process.** For random steps `e`, random letter sequences `x`, `y`
on `(Ω, P)` and a parameter `θ`: for every `t` and every list of columns `A` of length `t`, the
event that the first `t` steps with the letters they read form `A` is measurable, and its
probability is the joint weight `θ.toHMM.alignProb A`. -/
def IsPathLaw {Ω : Type*} [MeasurableSpace Ω] (θ : Param α) (P : Measure Ω)
    (e : Ω → ℕ → PairState) (x y : Ω → ℕ → α) : Prop :=
  ∀ (t : ℕ) (A : Alignment α), A.length = t →
    MeasurableSet {ω | pathAlignment (e ω) (x ω) (y ω) t = A} ∧
      P.real {ω | pathAlignment (e ω) (x ω) (y ω) t = A} = θ.toHMM.alignProb A

noncomputable section

private abbrev Column (α : Type*) := (α × α) ⊕ (α ⊕ α)

private def column : Column α → Option α × Option α
  | .inl (a, b) => (some a, some b)
  | .inr (.inl a) => (some a, none)
  | .inr (.inr b) => (none, some b)

private theorem column_injective : Function.Injective (column (α := α)) := by
  rintro (⟨a, b⟩ | a | b) (⟨c, d⟩ | c | d) h <;> simp_all [column]

private theorem column_ne_gap (c : Column α) : column c ≠ (none, none) := by
  rcases c with ⟨a, b⟩ | a | b <;> simp [column]

private theorem exists_column {c : Option α × Option α} (hc : c ≠ (none, none)) :
    ∃ d : Column α, column d = c := by
  rcases c with ⟨_ | a, _ | b⟩
  · exact (hc rfl).elim
  · exact ⟨.inr (.inr b), rfl⟩
  · exact ⟨.inr (.inl a), rfl⟩
  · exact ⟨.inl (a, b), rfl⟩

private def rows (A : Alignment α) : List α × List α :=
  (A.filterMap Prod.fst, A.filterMap Prod.snd)

private def score (θ : Param α) (A : Alignment α) : ℝ :=
  θ.criterion (rows A).1 (rows A).2

private def word {n : ℕ} (a : Fin n → Column α) : Alignment α :=
  List.ofFn fun i => column (a i)

private theorem word_injective {n : ℕ} :
    Function.Injective (word (α := α) (n := n)) := by
  intro a b h
  funext i
  apply column_injective
  exact congrFun (List.ofFn_injective h) i

private theorem length_word {n : ℕ} (a : Fin n → Column α) : (word a).length = n := by
  simp [word]

private theorem word_ne_gap {n : ℕ} (a : Fin n → Column α) (c : Option α × Option α)
    (hc : c ∈ word a) : c ≠ (none, none) := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  exact column_ne_gap (a i)

private theorem exists_word (A : Alignment α) (hA : ∀ c ∈ A, c ≠ (none, none)) :
    ∃ a : Fin A.length → Column α, word a = A := by
  classical
  let a (i : Fin A.length) := (exists_column (hA (A.get i) (List.get_mem A i))).choose
  refine ⟨a, List.ext_getElem (by simp [word]) fun i hi hi' => ?_⟩
  simpa [word, a] using (exists_column
    (hA (A.get ⟨i, hi'⟩) (List.get_mem A ⟨i, hi'⟩))).choose_spec

private def prev (p : Option (Column α)) : Option (Option α × Option α) := p.map column

private def kernel (θ : Param α) (p : Option (Column α)) (c : Column α) : ℝ :=
  θ.toHMM.toAutomaton.weight (prev p) (column c)

private theorem kernel_pos {θ : Param α} (hp : θ.Pos) (p : Option (Column α)) (c : Column α) :
    0 < kernel θ p c := by
  simpa [kernel, AlignmentAutomaton.alignWeight, ContextPairHMM.toAutomaton] using
    ContextPairHMM.alignWeight_pos hp.toHMM [column c]
      (by simpa using column_ne_gap c) (prev p)

private theorem start_sum {θ : Param α} (hp : θ.Pos) :
    θ.toHMM.start .M + θ.toHMM.start .X + θ.toHMM.start .Y = 1 := by
  apply PairState.stationaryDist_sum
  simp only [PairState.treeTotal]
  have ht (s : PairState) : 0 < PairState.treeWeight θ.trans s := by
    cases s <;> simp only [PairState.treeWeight] <;>
      exact add_pos (add_pos (mul_pos (hp.trans _ _) (hp.trans _ _))
        (mul_pos (hp.trans _ _) (hp.trans _ _))) (mul_pos (hp.trans _ _) (hp.trans _ _))
  exact (add_pos (add_pos (ht .M) (ht .X)) (ht .Y)).ne'

private theorem match_sum [Fintype α] {θ : Param α} (hs : θ.IsStochastic)
    (p : Option (Option α × Option α)) :
    ∑ a, ∑ b, θ.toHMM.matchEmit p a b = 1 := by
  rcases p with _ | ⟨_ | c, _ | d⟩ <;>
    simp [ContextPairHMM.matchEmit, Param.toHMM, hs.h_sum, hs.hCtx_sum]

private theorem sum_kernel [Fintype α] {θ : Param α} (hs : θ.IsStochastic) (hp : θ.Pos)
    (p : Option (Column α)) : ∑ c, kernel θ p c = 1 := by
  simp only [kernel, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ContextPairHMM.toAutomaton, column, colState, ContextPairHMM.emit]
  simp only [← Finset.mul_sum, match_sum hs, show θ.toHMM.emitX = θ.f from rfl,
    show θ.toHMM.emitY = θ.g from rfl, hs.f_sum, hs.g_sum, mul_one]
  cases p with
  | none => simpa only [← add_assoc, prev, Option.map_none, ContextPairHMM.stepWeight] using
      start_sum hp
  | some c => simpa only [← add_assoc, prev, Option.map_some, ContextPairHMM.stepWeight,
      Param.toHMM] using hs.trans_sum (colState (column c))

private def average [Fintype α] (K : Option (Column α) → Column α → ℝ) :
    ℕ → Option (Column α) → (Alignment α → ℝ) → ℝ
  | 0, _, F => F []
  | n + 1, p, F => ∑ c, K p c * average K n (some c) (fun A => F (column c :: A))

private theorem average_const [Fintype α] {K : Option (Column α) → Column α → ℝ}
    (hK : ∀ p, ∑ c, K p c = 1) (n : ℕ) (p : Option (Column α)) (r : ℝ) :
    average K n p (fun _ => r) = r := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [average]; simp only [ih, ← Finset.sum_mul, hK, one_mul]

private theorem average_mono [Fintype α] {K : Option (Column α) → Column α → ℝ}
    (hK : ∀ p c, 0 ≤ K p c) (n : ℕ) (p : Option (Column α)) {F G : Alignment α → ℝ}
    (h : ∀ A, A.length = n → F A ≤ G A) :
    average K n p F ≤ average K n p G := by
  induction n generalizing p F G with
  | zero => exact h [] rfl
  | succ n ih =>
    exact Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left
        (ih (some c) (fun A hA => h (column c :: A) (by simp [hA]))) (hK p c)

private theorem average_add [Fintype α] (K : Option (Column α) → Column α → ℝ)
    (n : ℕ) (p : Option (Column α)) (F G : Alignment α → ℝ) :
    average K n p (fun A => F A + G A) = average K n p F + average K n p G := by
  induction n generalizing p F G with
  | zero => rfl
  | succ n ih => simp only [average, ih, mul_add, Finset.sum_add_distrib]

private theorem average_scale [Fintype α] (K : Option (Column α) → Column α → ℝ)
    (n : ℕ) (p : Option (Column α)) (F : Alignment α → ℝ) (r : ℝ) :
    average K n p (fun A => r * F A) = r * average K n p F := by
  induction n generalizing p F with
  | zero => rfl
  | succ n ih =>
    simp only [average, ih, Finset.mul_sum]
    congr 1
    ext c
    ring

private theorem average_eq_sum [Fintype α] (θ : Param α) (n : ℕ) (p : Option (Column α))
    (F : Alignment α → ℝ) :
    average (kernel θ) n p F =
      ∑ a : Fin n → Column α, θ.toHMM.toAutomaton.alignWeight (prev p) (word a) * F (word a) := by
  induction n generalizing p F with
  | zero => simp [average, word, AlignmentAutomaton.alignWeight, ContextPairHMM.toAutomaton]
  | succ n ih =>
    rw [average]
    simp_rw [ih, Finset.mul_sum]
    let g (z : Column α × (Fin n → Column α)) :=
      kernel θ p z.1 * (θ.toHMM.toAutomaton.alignWeight (prev (some z.1)) (word z.2) *
        F (column z.1 :: word z.2))
    have hg : (∑ z, g z) = ∑ c, ∑ a, g (c, a) := Fintype.sum_prod_type g
    change (∑ c, ∑ a, g (c, a)) = _
    rw [← hg]
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Column α)) _ _ ?_
    rintro ⟨c, a⟩
    simp [g, word, List.ofFn_succ, AlignmentAutomaton.alignWeight, kernel, prev,
      mul_assoc, ContextPairHMM.toAutomaton]

private theorem integral_eq_average [Fintype α] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {θ : Param α} {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α}
    (hlaw : IsPathLaw θ P e x y) (F : Alignment α → ℝ) (n : ℕ) :
    (∫ ω, F (pathAlignment (e ω) (x ω) (y ω) n) ∂P) = average (kernel θ) n none F := by
  classical
  let E (a : Fin n → Column α) := {ω | pathAlignment (e ω) (x ω) (y ω) n = word a}
  have hE (a : Fin n → Column α) := hlaw n (word a) (length_word a)
  have hpoint (ω : Ω) :
      F (pathAlignment (e ω) (x ω) (y ω) n) =
        ∑ a : Fin n → Column α, (E a).indicator (fun _ => F (word a)) ω := by
    have hvalid : ∀ c ∈ pathAlignment (e ω) (x ω) (y ω) n, c ≠ (none, none) := by
      intro c hc
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
      exact pathColumn_ne _ _ _ _
    have hfind (A : Alignment α) (hA : A.length = n) (hv : ∀ c ∈ A, c ≠ (none, none)) :
        ∃ a : Fin n → Column α, word a = A := by
      subst n
      exact exists_word A hv
    obtain ⟨a, ha⟩ := hfind _ (length_pathAlignment _ _ _ _) hvalid
    rw [Finset.sum_eq_single a]
    · rw [Set.indicator_of_mem (show ω ∈ E a from ha.symm), ha]
    · intro b _ hba
      refine Set.indicator_of_notMem (fun hb => hba (word_injective ?_)) _
      exact (show pathAlignment (e ω) (x ω) (y ω) n = word b from hb).symm.trans ha.symm
    · simp
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun a _ =>
      Integrable.indicator (integrable_const (μ := P) (F (word a))) (hE a).1),
    average_eq_sum]
  congr 1
  ext a
  rw [integral_indicator_const _ (hE a).1, (hE a).2, smul_eq_mul]
  rfl

open Classical in
private def wordsOfLength [Fintype α] (n : ℕ) : Finset (Alignment α) :=
  Finset.univ.image (word (α := α) (n := n))

open Classical in
private def boundedWords [Fintype α] (N : ℕ) : Finset (Alignment α) :=
  (Finset.range (N + 1)).biUnion (wordsOfLength (α := α))

private theorem mem_wordsOfLength [Fintype α] {n : ℕ} {A : Alignment α} :
    A ∈ wordsOfLength n ↔ A.length = n ∧ ∀ c ∈ A, c ≠ (none, none) := by
  classical
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨length_word a, word_ne_gap a⟩
  · rintro ⟨h, hv⟩
    subst n
    obtain ⟨a, ha⟩ := exists_word A hv
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩

private theorem mem_boundedWords [Fintype α] {N : ℕ} {A : Alignment α} :
    A ∈ boundedWords N ↔ A.length ≤ N ∧ ∀ c ∈ A, c ≠ (none, none) := by
  classical
  constructor
  · intro h
    obtain ⟨k, hk, hA⟩ := Finset.mem_biUnion.mp h
    obtain ⟨rfl, hv⟩ := mem_wordsOfLength.mp hA
    exact ⟨by simpa using hk, hv⟩
  · rintro ⟨h, hv⟩
    exact Finset.mem_biUnion.mpr ⟨A.length, by simpa using h, mem_wordsOfLength.mpr ⟨rfl, hv⟩⟩

private theorem sum_boundedWords [Fintype α] (θ : Param α) (N : ℕ) (F : Alignment α → ℝ) :
    (∑ A ∈ boundedWords N, θ.toHMM.alignProb A * F A) =
      ∑ k ∈ Finset.range (N + 1), average (kernel θ) k none F := by
  classical
  rw [boundedWords, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    rw [wordsOfLength, Finset.sum_image (fun _ _ _ _ h => word_injective h), average_eq_sum]
    rfl
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      hij ((mem_wordsOfLength.mp h₁).1.symm.trans (mem_wordsOfLength.mp h₂).1)

private theorem length_le_rows (A : Alignment α) (hv : ∀ c ∈ A, c ≠ (none, none)) :
    A.length ≤ (rows A).1.length + (rows A).2.length := by
  induction A with
  | nil => simp
  | cons c A ih =>
    have h := ih (fun b hb => hv b (List.mem_cons_of_mem _ hb))
    have hc := hv c List.mem_cons_self
    rcases c with ⟨_ | a, _ | b⟩ <;> simp_all [rows] <;> omega

open Classical in
private theorem likelihood_eq_fiber [Fintype α] (θ : Param α) (N : ℕ)
    (u : List α × List α) (hu : u.1.length + u.2.length ≤ N) :
    θ.toHMM.likelihood u.1 u.2 =
      ∑ A ∈ (boundedWords N).filter (fun A => rows A = u), θ.toHMM.alignProb A := by
  classical
  rw [ContextPairHMM.likelihood_eq_sum, ← List.sum_toFinset _ (by
    rw [← alignmentsOf_eq_alignments]
    exact nodup_alignmentsOf u.1 u.2)]
  congr 1
  ext A
  simp only [List.mem_toFinset, mem_alignments, Finset.mem_filter, mem_boundedWords]
  constructor
  · rintro ⟨hv, h₁, h₂⟩
    have he : rows A = u := Prod.ext h₁ h₂
    refine ⟨⟨(length_le_rows A hv).trans ?_, hv⟩, he⟩
    rwa [he]
  · rintro ⟨⟨_, hv⟩, rfl⟩
    exact ⟨hv, rfl, rfl⟩

private theorem sum_likelihood_le [Fintype α] {θ : Param α} (hp : θ.Pos) (N : ℕ)
    (S : Finset (List α × List α)) (hS : ∀ u ∈ S, u.1.length + u.2.length ≤ N)
    (G : List α × List α → ℝ) (hG : ∀ u, 0 ≤ G u) :
    (∑ u ∈ S, θ.toHMM.likelihood u.1 u.2 * G u) ≤
      ∑ k ∈ Finset.range (N + 1), average (kernel θ) k none (G ∘ rows) := by
  classical
  rw [← sum_boundedWords]
  calc
    _ = ∑ u ∈ S, ∑ A ∈ (boundedWords N).filter (fun A => rows A = u),
          θ.toHMM.alignProb A * G (rows A) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [likelihood_eq_fiber θ N u (hS u hu), Finset.sum_mul]
      exact Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
    _ = ∑ A ∈ S.biUnion (fun u => (boundedWords N).filter (fun A => rows A = u)),
          θ.toHMM.alignProb A * G (rows A) := by
      rw [Finset.sum_biUnion]
      intro u _ v _ huv
      exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        huv ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hA => (Finset.mem_filter.mp (Finset.mem_biUnion.mp hA).choose_spec.2).1)
      (fun A _ _ => mul_nonneg (ContextPairHMM.alignWeight_nonneg hp.toHMM.nonneg A none)
        (hG (rows A)))

private theorem score_le [Fintype α] {θ : Param α} (hs : θ.IsStochastic) (hp : θ.Pos)
    (A : Alignment α) : score θ A ≤ 2 * A.length := by
  classical
  let u := rows A
  have hN : u.1.length + u.2.length ≤ 2 * A.length := by
    have h₁ := List.length_filterMap_le Prod.fst A
    have h₂ := List.length_filterMap_le Prod.snd A
    change (A.filterMap Prod.fst).length + (A.filterMap Prod.snd).length ≤ _
    omega
  have h := sum_likelihood_le hp (2 * A.length) {u} (by simpa using hN)
    (fun _ => 1) (fun _ => zero_le_one)
  simp only [Finset.sum_singleton, mul_one, Function.comp_def,
    average_const (sum_kernel hs hp), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have hlog := Real.log_le_sub_one_of_pos (Param.likelihood_pos hp u.1 u.2)
  change Real.log (θ.toHMM.likelihood u.1 u.2) ≤ _
  push_cast at h
  linarith

private instance : Fintype PairState :=
  ⟨{.M, .X, .Y}, by intro s; cases s <;> simp⟩

private theorem exists_lower_bound {ι : Type*} [Finite ι] [Nonempty ι]
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ f i := by
  obtain ⟨i, hi⟩ := Finite.exists_min f
  exact ⟨f i, hf i, hi⟩

private theorem exists_ge [Finite α] [Nonempty α] {θ : Param α} (hp : θ.Pos) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ θ.Ge δ := by
  let f : (PairState × PairState) ⊕ (α ⊕ α) ⊕ (α × α) ⊕ (α × α × α × α) → ℝ
    | .inl (s, t) => θ.trans s t
    | .inr (.inl (.inl a)) => θ.f a
    | .inr (.inl (.inr b)) => θ.g b
    | .inr (.inr (.inl (a, b))) => θ.h a b
    | .inr (.inr (.inr (a, b, c, d))) => θ.hCtx a b c d
  have hf : ∀ i, 0 < f i := by
    rintro (⟨s, t⟩ | (a | b) | ⟨a, b⟩ | ⟨a, b, c, d⟩)
    · exact hp.trans s t
    · exact hp.f a
    · exact hp.g b
    · exact hp.h a b
    · exact hp.hCtx a b c d
  obtain ⟨δ, hδ, hmin⟩ := exists_lower_bound f hf
  have hb (i) := (min_le_left δ (1 : ℝ)).trans (hmin i)
  exact ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _,
    ⟨fun s t => hb (.inl (s, t)), fun a => hb (.inr (.inl (.inl a))),
      fun b => hb (.inr (.inl (.inr b))), fun a b => hb (.inr (.inr (.inl (a, b)))),
      fun a b c d => hb (.inr (.inr (.inr (a, b, c, d))))⟩⟩

private theorem average_split_lower [Fintype α] {K : Option (Column α) → Column α → ℝ}
    (hn : ∀ p c, 0 ≤ K p c) (hs : ∀ p, ∑ c, K p c = 1)
    (F G : Alignment α → ℝ) (m n : ℕ) (p : Option (Column α)) (b : ℝ)
    (hb : ∀ q, b ≤ average K n q G) :
    average K m p F + b ≤
      average K (m + n) p (fun A => F (A.take m) + G (A.drop m)) := by
  induction m generalizing p F with
  | zero =>
    simp only [Nat.zero_add, List.take_zero, List.drop_zero, average]
    rw [average_add, average_const hs]
    exact add_le_add_right (hb p) _
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by omega, average, average]
    rw [← one_mul b, ← hs p, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← mul_add]
    simpa only [List.take_succ_cons, List.drop_succ_cons] using
      mul_le_mul_of_nonneg_left (ih (fun A => F (column c :: A)) (some c)) (hn p c)

private def firstAverage [Fintype α] (K : Option (Column α) → Column α → ℝ)
    (F : Alignment α → ℝ) (c : Column α) : ℕ → ℝ
  | 0 => F []
  | n + 1 => average K n (some c) (fun A => F (column c :: A))

private def leastAverage [Fintype α] [Nonempty α] (K : Option (Column α) → Column α → ℝ)
    (F : Alignment α → ℝ) (n : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun c => firstAverage K F c n

private theorem leastAverage_le [Fintype α] [Nonempty α]
    (K : Option (Column α) → Column α → ℝ) (F : Alignment α → ℝ) (c : Column α) (n : ℕ) :
    leastAverage K F n ≤ firstAverage K F c n :=
  Finset.inf'_le _ (Finset.mem_univ c)

private theorem le_leastAverage [Fintype α] [Nonempty α]
    (K : Option (Column α) → Column α → ℝ) (F : Alignment α → ℝ) (n : ℕ) (r : ℝ)
    (hr : ∀ c, r ≤ firstAverage K F c n) : r ≤ leastAverage K F n := by
  exact Finset.le_inf' _ _ fun c _ => hr c

private theorem leastAverage_le_average [Fintype α] [Nonempty α]
    {K : Option (Column α) → Column α → ℝ} (hn : ∀ p c, 0 ≤ K p c)
    (hs : ∀ p, ∑ c, K p c = 1) (F : Alignment α → ℝ) (n : ℕ) (p : Option (Column α)) :
    leastAverage K F n ≤ average K n p F := by
  cases n with
  | zero => exact leastAverage_le K F (Classical.choice inferInstance) 0
  | succ n =>
    rw [← one_mul (leastAverage K F (n + 1)), ← hs p, Finset.sum_mul, average]
    exact Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (leastAverage_le K F c (n + 1)) (hn p c)

private theorem leastAverage_cat [Fintype α] [Nonempty α]
    {K : Option (Column α) → Column α → ℝ} (hn : ∀ p c, 0 ≤ K p c)
    (hs : ∀ p, ∑ c, K p c = 1) {F : Alignment α → ℝ} (hzero : F [] = 0)
    {C : ℝ} (hC : C ≤ 0) (hcat : ∀ A B, C + F A + F B ≤ F (A ++ B)) (m n : ℕ) :
    C + leastAverage K F m + leastAverage K F n ≤ leastAverage K F (m + n) := by
  cases m with
  | zero =>
    have h := leastAverage_le K F (Classical.choice inferInstance) 0
    simp only [firstAverage, hzero] at h
    simp only [Nat.zero_add]
    linarith
  | succ m =>
    refine le_leastAverage K F _ _ fun c => ?_
    have h := average_split_lower hn hs (fun A => F (column c :: A)) F m n (some c)
      (leastAverage K F n) (leastAverage_le_average hn hs F n)
    have hc := average_mono hn (m + n) (some c)
      (F := fun A => C + (F (column c :: A.take m) + F (A.drop m)))
      (G := fun A => F (column c :: A)) (fun A _ => by
        simpa only [List.cons_append, List.take_append_drop, ← add_assoc] using
          hcat (column c :: A.take m) (A.drop m))
    rw [average_add, average_const hs] at hc
    have hm := leastAverage_le K F c (m + 1)
    change leastAverage K F (m + 1) ≤
      average K m (some c) (fun A => F (column c :: A)) at hm
    rw [show m + 1 + n = m + n + 1 by omega, firstAverage]
    linarith

-- Every row gives each valid column at least `ε` of its mass under the start distribution.
-- Deleting the first column gives the comparison with the worst initial column at time `n + 1`.
private theorem leastAverage_gap [Fintype α] [Nonempty α]
    {K : Option (Column α) → Column α → ℝ} {ε : ℝ} (hε : 0 < ε) (hn : ∀ p c, ε ≤ K p c)
    (hs : ∀ p, ∑ c, K p c = 1) {F : Alignment α → ℝ} {C : ℝ}
    (hcat : ∀ A B, C + F A + F B ≤ F (A ++ B)) (n : ℕ) (hn0 : 0 < n) :
    ε * (average K n none F - leastAverage K F n) ≤
      leastAverage K F (n + 1) - leastAverage K F n - (C + leastAverage K F 1) := by
  let g := leastAverage K F
  have hnonneg (p c) : 0 ≤ K p c := hε.le.trans (hn p c)
  have hrow (p : Option (Column α)) :
      ε * (average K n none F - g n) ≤ average K n p F - g n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
    have hdiff (q : Option (Column α)) :
        average K (m + 1) q F - g (m + 1) =
          ∑ c, K q c * (firstAverage K F c (m + 1) - g (m + 1)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
      rfl
    rw [hdiff, hdiff, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (leastAverage_le K F c _))
    have hle : K none c ≤ 1 := (Finset.single_le_sum (fun d _ => hnonneg none d)
      (Finset.mem_univ c)).trans_eq (hs none)
    exact (mul_le_mul_of_nonneg_left hle hε.le).trans (by simpa using hn p c)
  have hmin : C + g 1 + g n + ε * (average K n none F - g n) ≤ g (n + 1) := by
    apply le_leastAverage
    intro c
    have hc := average_mono hnonneg n (some c)
      (F := fun A => (C + F [column c]) + F A) (G := fun A => F (column c :: A))
      (fun A _ => hcat [column c] A)
    rw [average_add, average_const hs] at hc
    have h₁ : g 1 ≤ F [column c] := leastAverage_le K F c 1
    change _ ≤ average K n (some c) (fun A => F (column c :: A))
    linarith [hrow (some c)]
  linarith

private theorem normalized_tendsto [Fintype α] [Nonempty α]
    {K : Option (Column α) → Column α → ℝ} {ε : ℝ} (hε : 0 < ε) (hn : ∀ p c, ε ≤ K p c)
    (hs : ∀ p, ∑ c, K p c = 1) {F : Alignment α → ℝ} (hzero : F [] = 0)
    (hbound : ∀ A, F A ≤ 2 * A.length) {C : ℝ} (hC : C ≤ 0)
    (hcat : ∀ A B, C + F A + F B ≤ F (A ++ B)) :
    ∃ w : ℝ, Tendsto (fun n : ℕ => average K n none F / n) atTop (𝓝 w) := by
  let g := leastAverage K F
  have hnonneg (p c) : 0 ≤ K p c := hε.le.trans (hn p c)
  have hsub : Subadditive (fun n => -(g n + C)) := by
    intro m n
    have h := leastAverage_cat hnonneg hs hzero hC hcat m n
    change C + g m + g n ≤ g (m + n) at h
    linarith
  have hg (n : ℕ) : g n ≤ 2 * n := by
    refine (leastAverage_le_average hnonneg hs F n none).trans ?_
    rw [← average_const hs n none (2 * n)]
    exact average_mono hnonneg n none fun A hA => hA ▸ hbound A
  have hbelow : BddBelow (Set.range fun n : ℕ => -(g n + C) / n) := by
    refine ⟨-2, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases h : n = 0
    · simp [h]
    · apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr
      linarith [hg n]
  have hinv := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
    tendsto_natCast_atTop_atTop
  have hc (d : ℝ) : Tendsto (fun n : ℕ => d / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using hinv.const_mul d
  have hlim : Tendsto (fun n : ℕ => g n / n) atTop (𝓝 (-hsub.lim)) := by
    simpa only [neg_div, neg_neg, add_div, add_sub_cancel_right, sub_zero] using
      (hsub.tendsto_lim hbelow).neg.sub (hc C)
  have hnext : Tendsto (fun n : ℕ => g (n + 1) / n) atTop (𝓝 (-hsub.lim)) := by
    have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
      have h₁ : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / n) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (hc 1)
      refine h₁.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [add_div, div_self (Nat.cast_ne_zero.mpr hn)]
    have H := ((tendsto_add_atTop_iff_nat 1).2 hlim).mul hratio
    rw [mul_one] at H
    refine H.congr' (Eventually.of_forall fun n => ?_)
    push_cast
    rw [div_mul_div_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)]
  refine ⟨-hsub.lim, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim
    (h := fun n => g n / n + (g (n + 1) / n - g n / n - (C + g 1) / n) / ε) ?_ ?_ ?_⟩
  · simpa using hlim.add (((hnext.sub hlim).sub (hc (C + g 1))).div_const ε)
  · exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
      (leastAverage_le_average hnonneg hs F n none) (Nat.cast_nonneg n)
  · filter_upwards [eventually_gt_atTop 0] with n hn0
    have h := leastAverage_gap hε hn hs hcat n hn0
    change ε * (average K n none F - g n) ≤ g (n + 1) - g n - (C + g 1) at h
    have h' := div_le_div_of_nonneg_right h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    rw [mul_div_assoc, sub_div, sub_div, sub_div] at h'
    linarith [(le_div_iff₀ hε).mpr (by simpa [mul_comm] using h')]

private theorem criterion_tendsto [Fintype α] [Nonempty α] {θ₀ θ : Param α}
    (hs₀ : θ₀.IsStochastic) (hp₀ : θ₀.Pos) (hs : θ.IsStochastic) (hp : θ.Pos) :
    ∃ w : ℝ, Tendsto (fun n : ℕ => average (kernel θ₀) n none (score θ) / n) atTop (𝓝 w) := by
  obtain ⟨δ, hδ, hδ₁, hg⟩ := exists_ge hp
  obtain ⟨ε, hε, hK⟩ := exists_lower_bound
    (fun z : Option (Column α) × Column α => kernel θ₀ z.1 z.2)
    (fun z => kernel_pos hp₀ z.1 z.2)
  refine normalized_tendsto hε (fun p c => hK (p, c)) (sum_kernel hs₀ hp₀) ?_
    (score_le hs hp) (C := 2 * Real.log δ) ?_ ?_
  · simp [score, rows, Param.criterion, ContextPairHMM.likelihood, AlignmentAutomaton.sumDP_nil_nil,
      ContextPairHMM.toAutomaton]
  · linarith [Real.log_nonpos hδ.le hδ₁]
  · intro A B
    simpa only [score, rows, List.filterMap_append] using
      Param.criterion_append_ge hδ hg hs (rows A).1 (rows A).2 (rows B).1 (rows B).2

private theorem sum_wordsOfLength [Fintype α] (θ : Param α) (n : ℕ) (F : Alignment α → ℝ) :
    (∑ A ∈ wordsOfLength n, θ.toHMM.alignProb A * F A) = average (kernel θ) n none F := by
  classical
  rw [wordsOfLength, Finset.sum_image (fun _ _ _ _ h => word_injective h), average_eq_sum]
  rfl

-- Group by the two observed rows. Their fixed-time probability under the true law is
-- bounded by their likelihood, which includes all possible alignment lengths.
private theorem likelihood_ratio_moment [Fintype α] {θ₀ θ : Param α}
    (hp₀ : θ₀.Pos) (hp : θ.Pos) (G : List α × List α → ℝ) (hG : ∀ u, 0 ≤ G u)
    (n : ℕ) :
    average (kernel θ₀) n none
      (fun A => (θ.toHMM.likelihood (rows A).1 (rows A).2 /
        θ₀.toHMM.likelihood (rows A).1 (rows A).2) * G (rows A)) ≤
      ∑ k ∈ Finset.range (2 * n + 1), average (kernel θ) k none (G ∘ rows) := by
  classical
  let W := wordsOfLength (α := α) n
  let S := W.image rows
  let L (q : Param α) (u : List α × List α) := q.toHMM.likelihood u.1 u.2
  let f (u : List α × List α) := (L θ u / L θ₀ u) * G u
  have hS : ∀ u ∈ S, u.1.length + u.2.length ≤ 2 * n := by
    intro u hu
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hu
    have h₁ := List.length_filterMap_le Prod.fst A
    have h₂ := List.length_filterMap_le Prod.snd A
    have hlen := (mem_wordsOfLength.mp hA).1
    change (A.filterMap Prod.fst).length + (A.filterMap Prod.snd).length ≤ _
    omega
  rw [← sum_wordsOfLength]
  change (∑ A ∈ W, θ₀.toHMM.alignProb A * f (rows A)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (fun A hA => Finset.mem_image_of_mem rows hA)]
  refine le_trans (Finset.sum_le_sum (fun u hu => ?_)) (sum_likelihood_le hp _ S hS G hG)
  rw [show (∑ A ∈ W.filter (fun A => rows A = u), θ₀.toHMM.alignProb A * f (rows A)) =
      (∑ A ∈ W.filter (fun A => rows A = u), θ₀.toHMM.alignProb A) * f u by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]]
  have hL : 0 < L θ₀ u := Param.likelihood_pos hp₀ u.1 u.2
  have hf : 0 ≤ f u := mul_nonneg (div_nonneg (Param.likelihood_pos hp _ _).le hL.le) (hG u)
  calc
    _ ≤ L θ₀ u * f u := by
      apply mul_le_mul_of_nonneg_right _ hf
      dsimp only [L]
      rw [likelihood_eq_fiber θ₀ _ u (hS u hu)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) (fun A _ _ => ?_)
      · obtain ⟨hA, hrow⟩ := Finset.mem_filter.mp hA
        obtain ⟨hlen, hv⟩ := mem_wordsOfLength.mp hA
        exact Finset.mem_filter.mpr ⟨mem_boundedWords.mpr ⟨by omega, hv⟩, hrow⟩
      · exact ContextPairHMM.alignWeight_nonneg hp₀.toHMM.nonneg A none
    _ = L θ u * G u := by
      dsimp only [f]
      field_simp

private theorem score_gap_le_log [Fintype α] {θ₀ θ : Param α}
    (hs₀ : θ₀.IsStochastic) (hp₀ : θ₀.Pos) (hp : θ.Pos)
    (S : List α × List α → ℝ) (n : ℕ) {B : ℝ} (hB : 0 < B)
    (hM : (∑ k ∈ Finset.range (2 * n + 1),
      average (kernel θ) k none (fun A => Real.exp (S (rows A)))) ≤ B) :
    average (kernel θ₀) n none (score θ) - average (kernel θ₀) n none (score θ₀) +
      average (kernel θ₀) n none (S ∘ rows) ≤ Real.log B := by
  let K := kernel θ₀
  let R (A : Alignment α) :=
    (θ.toHMM.likelihood (rows A).1 (rows A).2 / θ₀.toHMM.likelihood (rows A).1 (rows A).2) *
      Real.exp (S (rows A))
  have hR : average K n none R ≤ B :=
    (likelihood_ratio_moment hp₀ hp (fun u => Real.exp (S u))
      (fun _ => (Real.exp_pos _).le) n).trans hM
  have hpnt (A : Alignment α) :
      score θ A + (-1) * score θ₀ A + S (rows A) ≤
        (Real.log B - 1) + B⁻¹ * R A := by
    have h₁ := Param.likelihood_pos hp (rows A).1 (rows A).2
    have h₀ := Param.likelihood_pos hp₀ (rows A).1 (rows A).2
    have hRpos : 0 < R A := mul_pos (div_pos h₁ h₀) (Real.exp_pos _)
    have h := Real.log_le_sub_one_of_pos (div_pos hRpos hB)
    rw [Real.log_div hRpos.ne' hB.ne'] at h
    rw [show Real.log (R A) = score θ A - score θ₀ A + S (rows A) by
      change Real.log (_ * _) = _
      rw [Real.log_mul (div_ne_zero h₁.ne' h₀.ne') (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div h₁.ne' h₀.ne']
      rfl, div_eq_inv_mul] at h
    linarith
  have h := average_mono (K := K) (fun p c => (kernel_pos hp₀ p c).le) n none
    (fun A _ => hpnt A)
  rw [average_add, average_add, average_scale, average_add, average_const (sum_kernel hs₀ hp₀),
    average_scale] at h
  have h' := mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr hB.le)
  rw [inv_mul_cancel₀ hB.ne'] at h'
  change average K n none (score θ) - average K n none (score θ₀) +
    average K n none (fun A => S (rows A)) ≤ Real.log B
  linarith

private theorem limit_gap [Fintype α] {θ₀ θ : Param α} (hs₀ : θ₀.IsStochastic)
    (hp₀ : θ₀.Pos) (hp : θ.Pos) {w w₀ : ℝ}
    (hw : Tendsto (fun n : ℕ => average (kernel θ₀) n none (score θ) / n) atTop (𝓝 w))
    (hw₀ : Tendsto (fun n : ℕ => average (kernel θ₀) n none (score θ₀) / n) atTop (𝓝 w₀))
    (S : List α × List α → ℝ) {d D η : ℝ} (hD : 0 < D) (hη : 0 ≤ η)
    (hmean : ∀ n : ℕ, average (kernel θ₀) n none (S ∘ rows) = n * d)
    (hM : ∀ k : ℕ, average (kernel θ) k none (fun A => Real.exp (S (rows A))) ≤
      D * Real.exp (η * k)) :
    w - w₀ + d ≤ 2 * η := by
  apply le_of_forall_pos_le_add
  intro r hr
  let M := max 1 (2 / r)
  have hMpos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hsum (n : ℕ) :
      (∑ k ∈ Finset.range (2 * n + 1),
        average (kernel θ) k none (fun A => Real.exp (S (rows A)))) ≤
        (M * D) * Real.exp ((2 * η + r) * n) := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (2 * n + 1), D * Real.exp (2 * η * n) := by
        refine Finset.sum_le_sum fun k hk => (hM k).trans ?_
        apply mul_le_mul_of_nonneg_left _ hD.le
        apply Real.exp_le_exp.mpr
        have hk' : (k : ℝ) ≤ 2 * n := by
          exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        nlinarith
      _ = (2 * n + 1 : ℝ) * (D * Real.exp (2 * η * n)) := by
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        have hMn : 2 * (n : ℝ) + 1 ≤ M * Real.exp (r * n) := by
          have h₁ := le_max_left 1 (2 / r)
          have h₂ := (div_le_iff₀ hr).mp (le_max_right 1 (2 / r))
          have h₃ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r * n)) hMpos.le
          nlinarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        convert mul_le_mul_of_nonneg_right hMn
          (mul_nonneg hD.le (Real.exp_pos (2 * η * n)).le) using 1
        rw [add_mul, Real.exp_add]
        ring
  have hlim : Tendsto (fun n : ℕ => Real.log (M * D) / n + (2 * η + r)) atTop (𝓝 (2 * η + r)) := by
    have hinv := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
      tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero, zero_add] using
      (hinv.const_mul (Real.log (M * D))).add_const (2 * η + r)
  refine le_of_tendsto_of_tendsto ((hw.sub hw₀).add_const d) hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hMD := mul_pos hMpos hD
  have h := score_gap_le_log hs₀ hp₀ hp (S := S) n
    (mul_pos hMD (Real.exp_pos _)) (hsum n)
  rw [hmean, Real.log_mul hMD.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h' := div_le_div_of_nonneg_right h hn'.le
  simpa only [add_div, sub_div, mul_div_cancel_left₀ _ hn'.ne',
    mul_div_cancel_right₀ _ hn'.ne'] using h'

private def rowSum (f g : α → ℝ) (u : List α × List α) : ℝ :=
  (u.1.map f).sum + (u.2.map g).sum

private def reward (f g : α → ℝ) (c : Option α × Option α) : ℝ :=
  (c.1.elim 0 f) + (c.2.elim 0 g)

private theorem rowSum_cons (f g : α → ℝ) (c : Option α × Option α) (A : Alignment α) :
    rowSum f g (rows (c :: A)) = reward f g c + rowSum f g (rows A) := by
  rcases c with ⟨_ | a, _ | b⟩ <;> simp [rowSum, rows, reward] <;> ring

private theorem exponential_average [Fintype α] {K : Option (Column α) → Column α → ℝ}
    (hn : ∀ p c, 0 ≤ K p c) (f g : α → ℝ) (H : Option (Column α) → ℝ) {B τ η : ℝ}
    (hB : ∀ p, 0 ≤ B + H p) (hτ : 0 ≤ τ)
    (hstep : ∀ p, (∑ c, K p c * Real.exp
      (τ * (reward f g (column c) + H (some c) - H p))) ≤ Real.exp η)
    (n : ℕ) (p : Option (Column α)) :
    average K n p (fun A => Real.exp (τ * rowSum f g (rows A))) ≤
      Real.exp (τ * (B + H p) + η * n) := by
  induction n generalizing p with
  | zero =>
    simp only [average, rows, rowSum, List.filterMap_nil, List.map_nil, List.sum_nil, add_zero,
      Nat.cast_zero, mul_zero, Real.exp_zero, Real.one_le_exp_iff]
    exact mul_nonneg hτ (hB p)
  | succ n ih =>
    simp only [average, rowSum_cons, mul_add, Real.exp_add, average_scale]
    calc
      _ ≤ ∑ c, K p c * (Real.exp (τ * reward f g (column c)) *
            Real.exp (τ * (B + H (some c)) + η * n)) :=
        Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih (some c))
            (Real.exp_pos _).le) (hn p c)
      _ = Real.exp (τ * (B + H p) + η * n) *
            ∑ c, K p c * Real.exp (τ * (reward f g (column c) + H (some c) - H p)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Real.exp_add, mul_comm (Real.exp _) (K p c * _), mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by
        simpa only [← Real.exp_add, Nat.cast_succ, mul_add, mul_one, add_assoc] using
          mul_le_mul_of_nonneg_left (hstep p) (Real.exp_pos (τ * (B + H p) + η * n)).le

private theorem exists_tilt [Fintype α] [Nonempty α] {K : Option (Column α) → Column α → ℝ}
    (hn : ∀ p c, 0 ≤ K p c) (hs : ∀ p, ∑ c, K p c = 1)
    (f g : α → ℝ) (H : Option (Column α) → ℝ) {d : ℝ} (hd : 0 < d)
    (hcenter : ∀ p, ∑ c, K p c * (reward f g (column c) + H (some c) - H p) = 0) :
    ∃ τ > 0, ∃ D > 0, ∀ k : ℕ,
      average K k none (fun A => Real.exp (τ * rowSum f g (rows A))) ≤
        D * Real.exp ((τ * d / 4) * k) := by
  let z (p : Option (Column α)) (c : Column α) := reward f g (column c) + H (some c) - H p
  obtain ⟨j, hj⟩ := Finite.exists_max
    (fun j : Option (Column α) × Column α => |z j.1 j.2|)
  let T := max 1 |z j.1 j.2|
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hz (p c) : |z p c| ≤ T := (hj (p, c)).trans (le_max_right _ _)
  let τ := min (1 / T) (d / (4 * T ^ 2))
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  let η := τ * d / 4
  have hstep (p : Option (Column α)) :
      (∑ c, K p c * Real.exp (τ * z p c)) ≤ Real.exp η := by
    have hpnt (c : Column α) : Real.exp (τ * z p c) ≤ 1 + τ * z p c + η := by
      have hsmall : |τ * z p c| ≤ 1 := by
        rw [abs_mul, abs_of_pos hτ]
        exact (mul_le_mul_of_nonneg_left (hz p c) hτ.le).trans
          ((le_div_iff₀ hT).mp (min_le_left _ _))
      have hsq : (τ * z p c) ^ 2 ≤ η := by
        have hzsq : z p c ^ 2 ≤ T ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hT] using hz p c)
        have hτT := (le_div_iff₀ (show 0 < 4 * T ^ 2 by positivity)).mp
          (min_le_right (1 / T) (d / (4 * T ^ 2)))
        calc
          (τ * z p c) ^ 2 ≤ τ ^ 2 * T ^ 2 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left hzsq (sq_nonneg _)
          _ ≤ η := by
            dsimp [η]
            nlinarith [mul_le_mul_of_nonneg_left hτT hτ.le]
      linarith [(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hsmall)]
    calc
      _ ≤ ∑ c, K p c * (1 + τ * z p c + η) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hpnt c) (hn p c)
      _ = 1 + η := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, ← mul_left_comm τ,
          ← Finset.mul_sum, ← Finset.sum_mul, hs, show ∑ c, K p c * z p c = 0 from hcenter p,
          mul_zero, add_zero, one_mul]
      _ ≤ _ := by simpa only [add_comm 1 η] using Real.add_one_le_exp η
  obtain ⟨p, hp⟩ := Finite.exists_max (fun p : Option (Column α) => |H p|)
  let B := |H p|
  have hb (q : Option (Column α)) : 0 ≤ B + H q := by
    linarith [(neg_le_abs (H q)).trans (hp q)]
  refine ⟨τ, hτ, Real.exp (τ * (B + H none)), Real.exp_pos _, fun k => ?_⟩
  rw [← Real.exp_add]
  exact exponential_average hn f g H hb hτ.le hstep k none


private def stateAverage (p d : PairState → ℝ) : ℝ :=
  p .M * d .M + p .X * d .X + p .Y * d .Y

private def transition (θ : Param α) (d : PairState → ℝ) (s : PairState) : ℝ :=
  stateAverage (θ.trans s) d

private def stationaryMean (θ : Param α) (d : PairState → ℝ) : ℝ :=
  stateAverage (PairState.stationaryDist θ.trans) d

private theorem stationaryMean_transition [Fintype α] {θ : Param α} (hs : θ.IsStochastic)
    (d : PairState → ℝ) : stationaryMean θ (transition θ d) = stationaryMean θ d := by
  unfold stationaryMean transition stateAverage
  linear_combination
    d .M * PairState.stationaryDist_mul hs.trans_sum .M +
    d .X * PairState.stationaryDist_mul hs.trans_sum .X +
    d .Y * PairState.stationaryDist_mul hs.trans_sum .Y

private def state (c : Column α) : PairState := colState (column c)

private def emissionMeans [Fintype α] (θ : Param α) (p : Option (Option α × Option α))
    (f g : α → ℝ) : PairState → ℝ
  | .M => ∑ a, ∑ b, θ.toHMM.matchEmit p a b * (f a + g b)
  | .X => ∑ a, θ.f a * f a
  | .Y => ∑ b, θ.g b * g b

private theorem kernel_reward [Fintype α] {θ : Param α} (hs : θ.IsStochastic)
    (p : Option (Column α)) (f g : α → ℝ) (a : PairState → ℝ) :
    (∑ c, kernel θ p c * (reward f g (column c) + a (state c))) =
      stateAverage (θ.toHMM.stepWeight (prev p)) (fun s => emissionMeans θ (prev p) f g s + a s)
    := by
  simp only [kernel, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ContextPairHMM.toAutomaton, column, colState, ContextPairHMM.emit, reward,
    Option.elim, add_zero, zero_add, state, stateAverage, emissionMeans,
    mul_assoc, ← Finset.mul_sum,
    show θ.toHMM.emitX = θ.f from rfl, show θ.toHMM.emitY = θ.g from rfl]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, match_sum hs,
    hs.f_sum, hs.g_sum, one_mul]
  ring

private theorem average_reward_succ [Fintype α] (θ : Param α) (p : Option (Column α))
    (hs : θ.IsStochastic) (hp : θ.Pos) (f g : α → ℝ) (n : ℕ) :
    average (kernel θ) (n + 1) p (rowSum f g ∘ rows) =
      ∑ c, kernel θ p c * (reward f g (column c) +
        average (kernel θ) n (some c) (rowSum f g ∘ rows)) := by
  simp only [average, Function.comp_def, rowSum_cons, average_add, average_const (sum_kernel hs hp)]

private theorem average_reward [Fintype α] {θ : Param α} (hs : θ.IsStochastic)
    (hp : θ.Pos) (f g : α → ℝ) (d : PairState → ℝ)
    (hd : ∀ p, emissionMeans θ p f g = d) (n : ℕ) :
    average (kernel θ) n none (rowSum f g ∘ rows) = n * stationaryMean θ d := by
  let r : ℕ → PairState → ℝ := Nat.rec (fun _ => 0)
    (fun _ a => transition θ (fun s => d s + a s))
  have hr (n : ℕ) (c : Column α) :
      average (kernel θ) n (some c) (rowSum f g ∘ rows) = r n (state c) := by
    induction n generalizing c with
    | zero => simp [r, average, rowSum, rows]
    | succ n ih =>
      rw [average_reward_succ θ _ hs hp]
      simp_rw [ih]
      rw [kernel_reward hs, hd]
      rfl
  have hstat (n : ℕ) : stationaryMean θ (r n) = n * stationaryMean θ d := by
    induction n with
    | zero => simp [r, stationaryMean, stateAverage]
    | succ n ih =>
      change stationaryMean θ (transition θ (fun s => d s + r n s)) = _
      rw [stationaryMean_transition hs]
      have h : stationaryMean θ (fun s => d s + r n s) =
          stationaryMean θ d + stationaryMean θ (r n) := by
        simp only [stationaryMean, stateAverage]
        ring
      rw [h, ih, Nat.cast_succ]
      ring
  cases n with
  | zero => simp [average, rowSum, rows]
  | succ n =>
    rw [average_reward_succ θ _ hs hp]
    simp_rw [hr n]
    rw [kernel_reward hs, hd]
    change stationaryMean θ (fun s => d s + r n s) = _
    rw [show stationaryMean θ (fun s => d s + r n s) =
        stationaryMean θ d + stationaryMean θ (r n) by
      simp only [stationaryMean, stateAverage]
      ring, hstat, Nat.cast_succ]
    ring

-- Solve the Poisson equation with the potential at M fixed to zero.
-- Stationarity makes the equation at M follow from the other two.
private theorem exists_state_potential [Fintype α] {θ : Param α} (hs : θ.IsStochastic)
    (hp : θ.Pos) (d : PairState → ℝ) (hd : stationaryMean θ d = 0) :
    ∃ u : PairState → ℝ, ∀ s, transition θ (fun j => d j + u j) s = u s := by
  let r := transition θ d
  let a := θ.trans .X .M + θ.trans .X .Y
  let b := θ.trans .Y .M + θ.trans .Y .X
  let Δ := a * b - θ.trans .X .Y * θ.trans .Y .X
  have hΔ : 0 < Δ := by
    dsimp only [Δ, a, b]
    nlinarith [mul_pos (hp.trans .X .M) (hp.trans .Y .M),
      mul_pos (hp.trans .X .M) (hp.trans .Y .X),
      mul_pos (hp.trans .X .Y) (hp.trans .Y .M)]
  let u : PairState → ℝ
    | .M => 0
    | .X => (b * r .X + θ.trans .X .Y * r .Y) / Δ
    | .Y => (a * r .Y + θ.trans .Y .X * r .X) / Δ
  have hX : a * u .X - θ.trans .X .Y * u .Y = r .X := by
    dsimp only [u]
    field_simp [hΔ.ne']
    dsimp only [Δ]
    ring
  have hY : b * u .Y - θ.trans .Y .X * u .X = r .Y := by
    dsimp only [u]
    field_simp [hΔ.ne']
    dsimp only [Δ]
    ring
  let v s := transition θ (fun j => d j + u j) s - u s
  have hvX : v .X = 0 := by
    simp only [v, transition, stateAverage, show u .M = 0 from rfl, add_zero]
    dsimp only [a, r, transition, stateAverage] at hX
    linear_combination -hX + u .X * hs.trans_sum .X
  have hvY : v .Y = 0 := by
    simp only [v, transition, stateAverage, show u .M = 0 from rfl, add_zero]
    dsimp only [b, r, transition, stateAverage] at hY
    linear_combination -hY + u .Y * hs.trans_sum .Y
  have hv : stationaryMean θ v = 0 := by
    have h := stationaryMean_transition hs (fun j => d j + u j)
    simp only [stationaryMean, stateAverage] at h hd ⊢
    dsimp only [v]
    linear_combination h + hd
  have hvM : v .M = 0 := by
    have hm := PairState.stationaryDist_pos hp.trans .M
    have h : PairState.stationaryDist θ.trans .M * v .M = 0 := by
      simpa only [stationaryMean, stateAverage, hvX, hvY, mul_zero, add_zero] using hv
    exact (mul_eq_zero.mp h).resolve_left hm.ne'
  refine ⟨u, fun s => sub_eq_zero.mp ?_⟩
  cases s
  · exact hvM
  · exact hvX
  · exact hvY

private theorem strict_gap_of_reward [Fintype α] [Nonempty α] {θ₀ θ : Param α}
    (hs₀ : θ₀.IsStochastic) (hp₀ : θ₀.Pos) (hs : θ.IsStochastic) (hp : θ.Pos)
    {w w₀ : ℝ}
    (hw : Tendsto (fun n : ℕ => average (kernel θ₀) n none (score θ) / n) atTop (𝓝 w))
    (hw₀ : Tendsto (fun n : ℕ => average (kernel θ₀) n none (score θ₀) / n) atTop (𝓝 w₀))
    (f g : α → ℝ) (d₀ d : PairState → ℝ)
    (h₀ : ∀ p, emissionMeans θ₀ p f g = d₀) (hθ : ∀ p, emissionMeans θ p f g = d)
    (hdrift : 0 < stationaryMean θ₀ d₀) (hcenter : stationaryMean θ d = 0) :
    w < w₀ := by
  obtain ⟨u, hu⟩ := exists_state_potential hs hp d hcenter
  let H : Option (Column α) → ℝ
    | none => stationaryMean θ (fun s => d s + u s)
    | some c => u (state c)
  have hH (p) :
      (∑ c, kernel θ p c * (reward f g (column c) + H (some c) - H p)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_kernel hs hp, one_mul]
    change (∑ c, kernel θ p c * (reward f g (column c) + u (state c))) - H p = 0
    rw [kernel_reward hs, hθ]
    apply sub_eq_zero.mpr
    cases p with
    | none => rfl
    | some c => exact hu (state c)
  obtain ⟨τ, hτ, D, hD, hM⟩ := exists_tilt (fun p c => (kernel_pos hp p c).le)
    (sum_kernel hs hp) f g H hdrift hH
  have h := limit_gap hs₀ hp₀ hp hw hw₀ (fun u => τ * rowSum f g u) hD
    (by positivity : 0 ≤ τ * stationaryMean θ₀ d₀ / 4) (d := τ * stationaryMean θ₀ d₀)
    (fun n => by
      change average (kernel θ₀) n none (fun A => τ * (rowSum f g ∘ rows) A) = _
      rw [average_scale, average_reward hs₀ hp₀ f g d₀ h₀]
      ring) hM
  nlinarith [mul_pos hτ hdrift]


private def stepReward (a b : ℝ) : PairState → ℝ
  | .M => a + b
  | .X => a
  | .Y => b

private theorem stationaryMean_stepReward (θ : Param α) (a b : ℝ) :
    stationaryMean θ (stepReward a b) = a * θ.meanStep.1 + b * θ.meanStep.2 := by
  simp only [stationaryMean, stateAverage, stepReward, Param.meanStep]
  ring

private theorem emissionMeans_const [Fintype α] {θ : Param α} (hs : θ.IsStochastic)
    (p : Option (Option α × Option α)) (a b : ℝ) :
    emissionMeans θ p (fun _ => a) (fun _ => b) = stepReward a b := by
  funext s
  cases s <;> simp only [emissionMeans, stepReward, ← Finset.sum_mul, match_sum hs,
    hs.f_sum, hs.g_sum, one_mul]

private theorem meanStep_fst_pos {θ : Param α} (hp : θ.Pos) : 0 < θ.meanStep.1 :=
  add_pos (PairState.stationaryDist_pos hp.trans .M) (PairState.stationaryDist_pos hp.trans .X)

-- The reward is a linear functional of the two row lengths. Its coefficients are
-- perpendicular to the candidate mean step, and its mean under the true model is positive.
private theorem strict_gap_of_direction [Fintype α] [Nonempty α] {θ₀ θ : Param α}
    (hs₀ : θ₀.IsStochastic) (hp₀ : θ₀.Pos) (hs : θ.IsStochastic) (hp : θ.Pos)
    {w w₀ : ℝ}
    (hw : Tendsto (fun n : ℕ => average (kernel θ₀) n none (score θ) / n) atTop (𝓝 w))
    (hw₀ : Tendsto (fun n : ℕ => average (kernel θ₀) n none (score θ₀) / n) atTop (𝓝 w₀))
    (hne : ∀ c : ℝ, 0 < c → θ.meanStep ≠ c • θ₀.meanStep) : w < w₀ := by
  let a := θ.meanStep.2
  let b := -θ.meanStep.1
  let L := a * θ₀.meanStep.1 + b * θ₀.meanStep.2
  have hL : L ≠ 0 := by
    intro hz
    have h₀ := meanStep_fst_pos hp₀
    apply hne (θ.meanStep.1 / θ₀.meanStep.1) (div_pos (meanStep_fst_pos hp) h₀)
    apply Prod.ext
    · change θ.meanStep.1 = (θ.meanStep.1 / θ₀.meanStep.1) * θ₀.meanStep.1
      rw [div_mul_cancel₀ _ h₀.ne']
    · change θ.meanStep.2 = (θ.meanStep.1 / θ₀.meanStep.1) * θ₀.meanStep.2
      rw [div_mul_eq_mul_div, eq_div_iff h₀.ne']
      dsimp only [L, a, b] at hz
      linarith only [hz]
  refine strict_gap_of_reward hs₀ hp₀ hs hp hw hw₀
    (fun _ => L * a) (fun _ => L * b) (stepReward (L * a) (L * b)) (stepReward (L * a) (L * b))
    (fun p => emissionMeans_const hs₀ p _ _) (fun p => emissionMeans_const hs p _ _) ?_ ?_
  · rw [stationaryMean_stepReward, mul_assoc, mul_assoc, ← mul_add]
    exact mul_self_pos.mpr hL
  · rw [stationaryMean_stepReward]
    dsimp only [a, b]
    ring

private theorem emissionMeans_marginals [Fintype α] {θ : Param α}
    (hm : θ.HasMarginals) (p : Option (Option α × Option α)) (f g : α → ℝ) :
    emissionMeans θ p f g = stepReward (∑ a, θ.f a * f a) (∑ b, θ.g b * g b) := by
  have hfst (a : α) : ∑ b, θ.toHMM.matchEmit p a b = θ.f a := by
    rcases p with _ | ⟨_ | c, _ | d⟩ <;>
      simp [ContextPairHMM.matchEmit, Param.toHMM, hm.h_fst, hm.hCtx_fst]
  have hsnd (b : α) : ∑ a, θ.toHMM.matchEmit p a b = θ.g b := by
    rcases p with _ | ⟨_ | c, _ | d⟩ <;>
      simp [ContextPairHMM.matchEmit, Param.toHMM, hm.h_snd, hm.hCtx_snd]
  have hswap : (∑ a, ∑ b, θ.toHMM.matchEmit p a b * g b) =
      ∑ b, ∑ a, θ.toHMM.matchEmit p a b * g b := Finset.sum_comm
  funext s
  cases s <;> simp only [emissionMeans, stepReward]
  simp only [mul_add, Finset.sum_add_distrib, hswap, ← Finset.sum_mul, hfst, hsnd]

open Classical in
private def letterReward (p q : α → ℝ) (a b : α) : ℝ :=
  (q a - p a) * ((if b = a then 1 else 0) - p a)

private theorem letterReward_mean [Fintype α] (p q r : α → ℝ) (hs : ∑ a, r a = 1) (a : α) :
    ∑ b, r b * letterReward p q a b = (q a - p a) * (r a - p a) := by
  classical
  simp only [letterReward, ← mul_left_comm (q a - p a), ← Finset.mul_sum,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem strict_gap_of_marginals [Fintype α] [Nonempty α] {θ₀ θ : Param α}
    (hs₀ : θ₀.IsStochastic) (hp₀ : θ₀.Pos) (hs : θ.IsStochastic) (hp : θ.Pos)
    {w w₀ : ℝ}
    (hw : Tendsto (fun n : ℕ => average (kernel θ₀) n none (score θ) / n) atTop (𝓝 w))
    (hw₀ : Tendsto (fun n : ℕ => average (kernel θ₀) n none (score θ₀) / n) atTop (𝓝 w₀))
    (hm₀ : θ₀.HasMarginals) (hm : θ.HasMarginals) (hne : θ.f ≠ θ₀.f ∨ θ.g ≠ θ₀.g) :
    w < w₀ := by
  classical
  have applyReward (f g : α → ℝ)
      (hdrift : 0 < (∑ a, θ₀.f a * f a) * θ₀.meanStep.1 +
        (∑ b, θ₀.g b * g b) * θ₀.meanStep.2)
      (hcenter : (∑ a, θ.f a * f a) * θ.meanStep.1 +
        (∑ b, θ.g b * g b) * θ.meanStep.2 = 0) : w < w₀ := by
    refine strict_gap_of_reward hs₀ hp₀ hs hp hw hw₀ f g _ _
      (fun p => emissionMeans_marginals hm₀ p f g) (fun p => emissionMeans_marginals hm p f g)
      ?_ ?_ <;> rwa [stationaryMean_stepReward]
  have h₂ : 0 < θ₀.meanStep.2 :=
    add_pos (PairState.stationaryDist_pos hp₀.trans .M) (PairState.stationaryDist_pos hp₀.trans .Y)
  rcases hne with h | h
  · obtain ⟨a, ha⟩ := not_forall.mp (fun h' => h (funext h'))
    refine applyReward (letterReward θ.f θ₀.f a) (fun _ => 0) ?_ ?_
    · have hd : θ₀.f a - θ.f a ≠ 0 := sub_ne_zero.mpr fun he => ha he.symm
      simpa only [letterReward_mean θ.f θ₀.f θ₀.f hs₀.f_sum, mul_zero, Finset.sum_const_zero,
        zero_mul, add_zero] using mul_pos (mul_self_pos.mpr hd) (meanStep_fst_pos hp₀)
    · simp only [letterReward_mean θ.f θ₀.f θ.f hs.f_sum, sub_self, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
  · obtain ⟨b, hb⟩ := not_forall.mp (fun h' => h (funext h'))
    refine applyReward (fun _ => 0) (letterReward θ.g θ₀.g b) ?_ ?_
    · have hd : θ₀.g b - θ.g b ≠ 0 := sub_ne_zero.mpr fun he => hb he.symm
      simpa only [letterReward_mean θ.g θ₀.g θ₀.g hs₀.g_sum, mul_zero, Finset.sum_const_zero,
        zero_mul, zero_add] using mul_pos (mul_self_pos.mpr hd) h₂
    · simp only [letterReward_mean θ.g θ₀.g θ.g hs.g_sum, sub_self, mul_zero, zero_mul,
        Finset.sum_const_zero, zero_add]

end

/-- **The limit is largest at the true parameter** (Arribas-Gil and Matias 2011, Theorem, part ii).
Let `α` be finite, `P` a probability measure, `θ₀` and `θ` parameters in `Θ₀` (`InThetaZero`), and
let `e`, `x`, `y` have the law of `θ₀` (`IsPathLaw θ₀ P e x y`). Write `w_t(θ)` for
`θ.pathCriterion (e ω) (x ω) (y ω) t` and `E` for the expectation under `P`. Then the normalized
expectations `t⁻¹ E w_t(θ)` and `t⁻¹ E w_t(θ₀)` converge to limits `w` and `w₀` with `w ≤ w₀`, and
`w < w₀` when (A) `θ.meanStep ≠ c • θ₀.meanStep` for every `c > 0` (the mean steps `E_θ(ε₁)`,
`E_θ₀(ε₁)`, `Param.meanStep`), or (B) both `θ₀` and `θ` satisfy the marginal conditions
(`Param.HasMarginals`) and `θ.f ≠ θ₀.f` or `θ.g ≠ θ₀.g`.

Source: A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Theorem, part ii). -/
public theorem limit_le_limit_true [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {θ₀ θ : Param α} (h₀ : InThetaZero θ₀)
    (hθ : InThetaZero θ) {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α}
    (hlaw : IsPathLaw θ₀ P e x y) :
    ∃ w w₀ : ℝ,
      Tendsto (fun t : ℕ => (∫ ω, θ.pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop (𝓝 w) ∧
      Tendsto (fun t : ℕ => (∫ ω, θ₀.pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop (𝓝 w₀) ∧
      w ≤ w₀ ∧
      ((∀ c : ℝ, 0 < c → θ.meanStep ≠ c • θ₀.meanStep) ∨
          (θ₀.HasMarginals ∧ θ.HasMarginals ∧ (θ.f ≠ θ₀.f ∨ θ.g ≠ θ₀.g)) → w < w₀)
    := by
  obtain ⟨a, _, _⟩ := h₀.2.1.h_ne
  let _ : Nonempty α := ⟨a⟩
  have hs₀ := h₀.1
  have hp₀ := h₀.2.2
  have hs := hθ.1
  have hp := hθ.2.2
  obtain ⟨w, hw⟩ := criterion_tendsto hs₀ hp₀ hs hp
  obtain ⟨w₀, hw₀⟩ := criterion_tendsto hs₀ hp₀ hs₀ hp₀
  have hidentify (q : Param α) (n : ℕ) :
      (∫ ω, q.pathCriterion (e ω) (x ω) (y ω) n ∂P) =
        average (kernel θ₀) n none (score q) :=
    integral_eq_average P hlaw (score q) n
  refine ⟨w, w₀, ?_, ?_, ?_, ?_⟩
  · simpa only [hidentify] using hw
  · simpa only [hidentify] using hw₀
  · have h := limit_gap hs₀ hp₀ hp hw hw₀ (fun _ => 0) (D := 1) (η := 0) (d := 0)
      zero_lt_one le_rfl (fun n => by simp [Function.comp_def, average_const (sum_kernel hs₀ hp₀)])
      (fun k => by simp [average_const (sum_kernel hs hp)])
    linarith
  · rintro (h | ⟨hm₀, hm, h⟩)
    · exact strict_gap_of_direction hs₀ hp₀ hs hp hw hw₀ h
    · exact strict_gap_of_marginals hs₀ hp₀ hs hp hw hw₀ hm₀ hm h

end WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted
