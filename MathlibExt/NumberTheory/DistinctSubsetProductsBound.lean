/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sets with distinct subset products

We prove the upper bound in [Erdős Problem 795](https://www.erdosproblems.com/795),
following the prime-factor and counting ideas of Raghavan's
[*Sharp Bounds for Sets with Distinct Subset Products*](https://arxiv.org/abs/2501.02695v1).
Put the two largest prime factors above the cube-root threshold in separate vertex classes,
padding with `1` when needed. Short collisions in this bipartite graph cost only a
cube-root-sized term times powers of the logarithm. A ball-growing argument bounds the
remaining edges, charging vertices of left degree at most one separately so that the
error from this step is small relative to the square-root scale.
-/

open scoped BigOperators

namespace MathlibExt.NumberTheory.DistinctSubsetProductsErdosProblem795Wanted

/-- Distinct subsets of `A` have distinct products. -/
@[expose] public def HasDistinctSubsetProducts (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ A, ∏ a ∈ S, a = ∏ a ∈ T, a → S = T

/-- Erdős Problem 795: `g(n) ≤ π(n) + π(n^{1/2}) + o(n^{1/2} / log n)`, where `g(n)` is the largest
size of a subset of `{1, …, n}` with distinct subset products. -/
@[expose] public def distinctSubsetProductsBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ A ⊆ Finset.Icc 1 n,
    HasDistinctSubsetProducts A →
      (A.card : ℝ) ≤ Nat.primeCounting n + Nat.primeCounting (Nat.sqrt n) +
        ε * Real.sqrt n / Real.log n

/-! ## Counting edges with no short relation -/

private def NoShortCollision {E G : Type*} [AddCommMonoid G]
    (weight : E → G) (k : ℕ) (F : Finset E) : Prop :=
  ∀ ⦃S T : Finset E⦄, S ⊆ F → T ⊆ F → S.card + T.card ≤ k →
    (∑ e ∈ S, weight e) = ∑ e ∈ T, weight e → S = T

private theorem NoShortCollision.mono {E G : Type*} [AddCommMonoid G]
    {weight : E → G} {k : ℕ} {F F' : Finset E}
    (h : NoShortCollision weight k F) (hsub : F' ⊆ F) : NoShortCollision weight k F' := by
  intro S T hS hT
  exact h (hS.trans hsub) (hT.trans hsub)

section Balls

variable {E V G : Type*} [DecidableEq V] [AddCommGroup G]

private def incident (left right : E → V) (F : Finset E) (B : Finset V) : Finset E :=
  F.filter fun e => left e ∈ B ∨ right e ∈ B

private def internal (left right : E → V) (F : Finset E) (B : Finset V) : Finset E :=
  F.filter fun e => left e ∈ B ∧ right e ∈ B

private def ball (left right : E → V) (F : Finset E) (root : V) : ℕ → Finset V
  | 0 => {root}
  | i + 1 =>
    let B := ball left right F root i
    let I := incident left right F B
    B ∪ (I.image left ∪ I.image right)

variable (left right : E → V) (F : Finset E) (root : V)

private theorem ball_mono : Monotone (ball left right F root) :=
  monotone_nat_of_le_succ fun _ => Finset.subset_union_left

private theorem root_mem_ball (i : ℕ) : root ∈ ball left right F root i :=
  ball_mono left right F root (Nat.zero_le i) (Finset.mem_singleton_self _)

private theorem ball_subset {W : Finset V} (hr : root ∈ W)
    (hW : ∀ e ∈ F, left e ∈ W ∧ right e ∈ W) (i : ℕ) : ball left right F root i ⊆ W := by
  induction i with
  | zero => simpa [ball] using hr
  | succ i ih =>
    simp only [ball, Finset.union_subset_iff, Finset.image_subset_iff]
    exact ⟨ih, (fun e he => (hW e (Finset.mem_filter.mp he).1).1),
      fun e he => (hW e (Finset.mem_filter.mp he).1).2⟩

private theorem incident_subset_internal_succ (i : ℕ) :
    incident left right F (ball left right F root i) ⊆
      internal left right F (ball left right F root (i + 1)) := by
  intro e he
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, ?_, ?_⟩
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))

private theorem predecessor {i : ℕ} {v : V} (hv : v ∈ ball left right F root (i + 1))
    (hv' : v ∉ ball left right F root i) :
    ∃ e ∈ F, (left e ∈ ball left right F root i ∧ right e = v) ∨
      (right e ∈ ball left right F root i ∧ left e = v) := by
  simp only [ball, Finset.mem_union, Finset.mem_image, incident, Finset.mem_filter] at hv
  rcases hv with h | ⟨e, ⟨he, hl | hr⟩, rfl⟩ | ⟨e, ⟨he, hl | hr⟩, rfl⟩
  · exact (hv' h).elim
  · exact (hv' hl).elim
  · exact ⟨e, he, Or.inr ⟨hr, rfl⟩⟩
  · exact ⟨e, he, Or.inl ⟨hl, rfl⟩⟩
  · exact (hv' hr).elim

private noncomputable def level (v : V) : ℕ := by
  classical
  exact if h : ∃ i, v ∈ ball left right F root i then Nat.find h else 0

private theorem level_spec {v : V} (h : ∃ i, v ∈ ball left right F root i) :
    v ∈ ball left right F root (level left right F root v) := by
  classical
  simpa [level, h] using Nat.find_spec h

private theorem level_le {v : V} {i : ℕ} (h : v ∈ ball left right F root i) :
    level left right F root v ≤ i := by
  classical
  have hr : ∃ j, v ∈ ball left right F root j := ⟨i, h⟩
  simpa [level, hr] using Nat.find_min' hr h

/-- Each edge's sign is determined once, by the order of its endpoints in the
ball layers (with the original orientation breaking ties). -/
private noncomputable def forward (e : E) : Prop :=
  level left right F root (left e) ≤ level left right F root (right e)

private noncomputable def directedWeight (point : V → G) (e : E) : G := by
  classical
  exact if forward left right F root e then point (right e) - point (left e)
    else -(point (right e) - point (left e))

private theorem collision_of_directed_sums {k : ℕ} {point : V → G}
    (hn : NoShortCollision (fun e => point (right e) - point (left e)) k F)
    {S T : Finset E} (hS : S ⊆ F) (hT : T ⊆ F) (hsize : S.card + T.card ≤ k)
    (heq : (∑ e ∈ S, directedWeight left right F root point e) =
      ∑ e ∈ T, directedWeight left right F root point e) : S = T := by
  classical
  let p := forward left right F root
  let w := fun e => point (right e) - point (left e)
  let U := S.filter p ∪ T.filter (fun e => ¬ p e)
  let W := T.filter p ∪ S.filter (fun e => ¬ p e)
  have hd (X Y : Finset E) : Disjoint (X.filter p) (Y.filter fun e => ¬ p e) := by
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have hs (X : Finset E) : (∑ e ∈ X, directedWeight left right F root point e) =
      (∑ e ∈ X.filter p, w e) - ∑ e ∈ X.filter (fun e => ¬ p e), w e := by
    rw [← Finset.sum_filter_add_sum_filter_not X p (directedWeight left right F root point)]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro e he
    · exact ite_eq_left (Finset.mem_filter.mp he).2
    · exact ite_eq_right (Finset.mem_filter.mp he).2
  have hcard (X : Finset E) : (X.filter p).card + (X.filter fun e => ¬ p e).card = X.card := by
    rw [← Finset.card_union_of_disjoint (hd X X), Finset.filter_union_filter_not_eq]
  have hc : U.card + W.card ≤ k := by
    dsimp only [U, W]
    rw [Finset.card_union_of_disjoint (hd S T), Finset.card_union_of_disjoint (hd T S)]
    have hSc := hcard S
    have hTc := hcard T
    omega
  have hu : U ⊆ F := Finset.union_subset (Finset.filter_subset _ _ |>.trans hS)
    (Finset.filter_subset _ _ |>.trans hT)
  have hw : W ⊆ F := Finset.union_subset (Finset.filter_subset _ _ |>.trans hT)
    (Finset.filter_subset _ _ |>.trans hS)
  have he : U = W := hn hu hw hc (by
    change (∑ e ∈ U, w e) = ∑ e ∈ W, w e
    dsimp only [U, W]
    rw [Finset.sum_union (hd S T), Finset.sum_union (hd T S)]
    rw [hs S, hs T] at heq
    exact (sub_eq_sub_iff_add_eq_add.mp heq))
  ext e
  have h := Finset.ext_iff.mp he e
  by_cases hp : p e <;> simpa [U, W, hp, iff_comm] using h

/-- A predecessor path to a reached vertex, as the set of its edges. Edges of
this path strictly increase the layer; their directed weights telescope. -/
private theorem path_weights (point : V → G) {i : ℕ} {v : V}
    (hv : v ∈ ball left right F root i) :
    ∃ P ⊆ F, P.card ≤ i ∧
      (∀ e ∈ P, left e ∈ ball left right F root i ∧ right e ∈ ball left right F root i ∧
        level left right F root (left e) ≠ level left right F root (right e)) ∧
      (∑ e ∈ P, directedWeight left right F root point e) = point v - point root := by
  classical
  induction i generalizing v with
  | zero =>
    have : v = root := Finset.mem_singleton.mp hv
    subst v
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | succ i ih =>
    by_cases hv' : v ∈ ball left right F root i
    · rcases ih hv' with ⟨P, hP, hc, hend, hsum⟩
      exact ⟨P, hP, hc.trans (Nat.le_succ _), fun e he =>
        ⟨ball_mono left right F root (Nat.le_succ _) (hend e he).1,
          ball_mono left right F root (Nat.le_succ _) (hend e he).2.1, (hend e he).2.2⟩, hsum⟩
    have hvlev : i + 1 = level left right F root v := by
      apply Nat.le_antisymm _ (level_le left right F root hv)
      by_contra! hh
      exact hv' (ball_mono left right F root (by omega)
        (level_spec left right F root ⟨i + 1, hv⟩))
    have extend (e : E) (he : e ∈ F) (u : V) (hu : u ∈ ball left right F root i)
        (hor : (left e = u ∧ right e = v) ∨ (right e = u ∧ left e = v)) :
        ∃ P ⊆ F, P.card ≤ i + 1 ∧
          (∀ e ∈ P, left e ∈ ball left right F root (i + 1) ∧
            right e ∈ ball left right F root (i + 1) ∧
            level left right F root (left e) ≠ level left right F root (right e)) ∧
          (∑ e ∈ P, directedWeight left right F root point e) = point v - point root := by
      rcases ih hu with ⟨P, hP, hc, hend, hsum⟩
      have hlv := level_le left right F root hu
      have hex : e ∉ P := by
        intro hp
        rcases hor with ⟨_, heq⟩ | ⟨_, heq⟩
        · exact hv' (heq ▸ (hend e hp).2.1)
        · exact hv' (heq ▸ (hend e hp).1)
      have hum := ball_mono left right F root (Nat.le_succ i) hu
      have heInc : left e ∈ ball left right F root (i + 1) ∧
          right e ∈ ball left right F root (i + 1) ∧
          level left right F root (left e) ≠ level left right F root (right e) := by
        rcases hor with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> rw [hl, hr] <;>
          exact ⟨by assumption, by assumption, by omega⟩
      have heW : directedWeight left right F root point e = point v - point u := by
        rcases hor with ⟨hl, hr⟩ | ⟨hr, hl⟩
        · have hf : forward left right F root e := by unfold forward; rw [hl, hr]; omega
          simp [directedWeight, hf, hl, hr]
        · have hf : ¬ forward left right F root e := by unfold forward; rw [hl, hr]; omega
          simp [directedWeight, hf, hl, hr, neg_sub]
      refine ⟨insert e P, Finset.insert_subset he hP, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hex]; omega
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact heInc
        · exact ⟨ball_mono left right F root (Nat.le_succ _) (hend a ha).1,
            ball_mono left right F root (Nat.le_succ _) (hend a ha).2.1, (hend a ha).2.2⟩
      · rw [Finset.sum_insert hex, hsum, heW, sub_add_sub_cancel]
    rcases predecessor left right F root hv hv' with ⟨e, he, ⟨hl, hr⟩ | ⟨hr, hl⟩⟩
    · exact extend e he (left e) hl (Or.inl ⟨rfl, hr⟩)
    · exact extend e he (right e) hr (Or.inr ⟨rfl, hl⟩)

private noncomputable def upper (e : E) : V := by
  classical
  exact if forward left right F root e then right e else left e

private noncomputable def lower (e : E) : V := by
  classical
  exact if forward left right F root e then left e else right e

private theorem upper_lower (point : V → G) {e : E} {i : ℕ}
    (he : e ∈ internal left right F (ball left right F root i)) :
    upper left right F root e ∈ ball left right F root i ∧
      lower left right F root e ∈ ball left right F root i ∧
      level left right F root (lower left right F root e) ≤
        level left right F root (upper left right F root e) ∧
      directedWeight left right F root point e =
        point (upper left right F root e) - point (lower left right F root e) := by
  classical
  have hh := (Finset.mem_filter.mp he).2
  by_cases hf : forward left right F root e
  · simp only [upper, lower, directedWeight, ite_eq_left hf]
    exact ⟨hh.2, hh.1, hf, trivial⟩
  · have hl := (le_of_lt (Nat.lt_of_not_ge hf))
    simp only [upper, lower, directedWeight, ite_eq_right hf, neg_sub]
    exact ⟨hh.1, hh.2, hl, trivial⟩

private theorem upper_level_le {i : ℕ} {e : E}
    (hl : left e ∈ ball left right F root i) (hr : right e ∈ ball left right F root i) :
    level left right F root (upper left right F root e) ≤ i := by
  classical
  by_cases hf : forward left right F root e
  · simpa [upper, hf] using level_le left right F root hr
  · simpa [upper, hf] using level_le left right F root hl

private theorem upper_lower_level_eq {e : E}
    (h : level left right F root (lower left right F root e) =
      level left right F root (upper left right F root e)) :
    level left right F root (left e) = level left right F root (right e) := by
  classical
  by_cases hf : forward left right F root e
  · simpa [upper, lower, hf] using h
  · simpa [upper, lower, hf] using h.symm

/-- When no short sets of edges have the same weight, every edge inside a
ball is the unique incoming edge at its higher endpoint. -/
private theorem internal_card_le (point : V → G) {k i : ℕ}
    (hn : NoShortCollision (fun e => point (right e) - point (left e)) k F)
    (hi : 2 * (i + 1) ≤ k) :
    (internal left right F (ball left right F root i)).card ≤
      (ball left right F root i).card := by
  classical
  let B := ball left right F root i
  let J := internal left right F B
  let lev := level left right F root
  let up := upper left right F root
  let low := lower left right F root
  let w := directedWeight left right F root point
  have spec {e : E} (he : e ∈ J) :
      up e ∈ B ∧ low e ∈ B ∧ lev (low e) ≤ lev (up e) ∧
        w e = point (up e) - point (low e) := upper_lower left right F root point he
  have extend {e : E} (he : e ∈ J) : ∃ P ⊆ F, P.card ≤ i ∧ e ∉ P ∧
      (∀ a ∈ P, lev (up a) ≤ lev (low e)) ∧
      (∑ a ∈ insert e P, w a) = point (up e) - point root := by
    obtain ⟨_, hl, hle, hWe⟩ := spec he
    have hb := level_spec left right F root ⟨i, hl⟩
    obtain ⟨P, hP, hc, hh, hs⟩ := path_weights left right F root point hb
    have hend (a : E) (ha : a ∈ P) : lev (up a) ≤ lev (low e) :=
      upper_level_le left right F root (hh a ha).1 (hh a ha).2.1
    have hex : e ∉ P := fun h => (hh e h).2.2
      (upper_lower_level_eq left right F root (Nat.le_antisymm hle (hend e h)))
    refine ⟨P, hP, hc.trans (level_le left right F root hl), hex, hend, ?_⟩
    rw [Finset.sum_insert hex, hWe, hs, sub_add_sub_cancel]
  have strict {e : E} (he : e ∈ J) : lev (low e) < lev (up e) := by
    obtain ⟨hu, _, hle, _⟩ := spec he
    by_contra hlt
    have heq : lev (low e) = lev (up e) := Nat.le_antisymm hle (by omega)
    obtain ⟨P, hPF, hP, hex, _, hsum⟩ := extend he
    obtain ⟨Q, hQF, hQ, hQend, hQsum⟩ := path_weights left right F root point hu
    have heQ : e ∉ Q := fun h => (hQend e h).2.2
      (upper_lower_level_eq left right F root heq)
    have heF := (Finset.mem_filter.mp he).1
    have hsame := collision_of_directed_sums left right F root hn
      (Finset.insert_subset heF hPF) hQF (by rw [Finset.card_insert_of_notMem hex]; omega)
      (hsum.trans hQsum.symm)
    exact heQ (hsame ▸ Finset.mem_insert_self _ _)
  apply Finset.card_le_card_of_injOn up (fun e he => (spec he).1)
  intro e he a ha hea
  by_contra hne
  obtain ⟨P, hPF, hP, heP, _, hsumP⟩ := extend he
  obtain ⟨Q, hQF, hQ, haQ, hQend, hsumQ⟩ := extend ha
  have heQ : e ∉ Q := by
    intro h
    have h₁ := hQend e h
    have h₂ := strict ha
    rw [hea] at h₁
    exact (not_lt_of_ge h₁) h₂
  have heF := (Finset.mem_filter.mp he).1
  have haF := (Finset.mem_filter.mp ha).1
  have hsame := collision_of_directed_sums left right F root hn
    (Finset.insert_subset heF hPF) (Finset.insert_subset haF hQF) (by
      rw [Finset.card_insert_of_notMem heP, Finset.card_insert_of_notMem haQ]
      omega) (by rw [hsumP, hsumQ, hea])
  have hmem : e ∈ insert a Q := hsame ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_insert.mp hmem).elim hne heQ

private def ballRadius (n d : ℕ) : ℕ := 1 + d * (n.log2 + 1)

private def collisionSize (n d : ℕ) : ℕ := 2 * (ballRadius n d + 1)

/-- In a bounded nondecreasing sequence, there is a slowly growing step before
there is time for `log₂ n + 1` successive doublings. -/
private theorem slowGrowth (f : ℕ → ℕ) {n d : ℕ} (hd : 0 < d) (hf : Monotone f)
    (h₁ : 1 ≤ f 1) (hb : ∀ i, f i ≤ n) :
    ∃ i, 1 ≤ i ∧ i ≤ ballRadius n d ∧ d * f (i + 1) ≤ (d + 1) * f i := by
  by_contra h
  have next (i : ℕ) (hi : 1 ≤ i) (hii : i ≤ ballRadius n d) :
      (d + 1) * f i < d * f (i + 1) := by
    exact Nat.lt_of_not_ge fun hle => h ⟨i, hi, hii, hle⟩
  have grow (a j : ℕ) (ha : 1 ≤ a) (haj : a + j ≤ ballRadius n d) :
      d * f a + j * f a ≤ d * f (a + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj : a + j ≤ ballRadius n d := by omega
      have hnext := next (a + j) (by omega) hj
      have hprev := ih hj
      have hmono := hf (show a ≤ a + j by omega)
      simp only [Nat.succ_mul, Nat.add_assoc] at hnext ⊢
      omega
  have twice (a : ℕ) (ha : 1 ≤ a) (had : a + d ≤ ballRadius n d) :
      2 * f a ≤ f (a + d) := by
    have hmul := grow a d ha had
    apply Nat.le_of_mul_le_mul_left (c := d) _ hd
    calc
      d * (2 * f a) = d * f a + d * f a := by
        rw [show 2 * f a = f a + f a by omega, Nat.mul_add]
      _ ≤ _ := hmul
  have powers (j : ℕ) (hj : j ≤ n.log2 + 1) : 2 ^ j ≤ f (1 + d * j) := by
    induction j with
    | zero => simpa using h₁
    | succ j ih =>
      have h₀ := ih (by omega)
      have h₁ := twice (1 + d * j) (by omega) (by
        unfold ballRadius
        simpa [Nat.mul_succ, Nat.add_assoc] using
          Nat.add_le_add_left (Nat.mul_le_mul_left d hj) 1)
      rw [pow_succ', Nat.mul_succ, ← Nat.add_assoc]
      exact (Nat.mul_le_mul_left 2 h₀).trans h₁
  exact (Nat.not_lt_of_ge ((powers (n.log2 + 1) le_rfl).trans (hb _))) Nat.lt_log2_self

end Balls

/-- The edge count is within a factor `1 + 1/d` of the vertex count. Choose a
ball across whose boundary the number of incident edges grows slowly, charge
its internal edges to its vertices, and continue on the disjoint remainder. -/
private theorem sparse_edges {E V G : Type*} [AddCommGroup G]
    (left right : E → V) (point : V → G) {n d : ℕ} (hd : 0 < d)
    (F : Finset E) (W : Finset V) (hFn : F.card ≤ n)
    (hW : ∀ e ∈ F, left e ∈ W ∧ right e ∈ W)
    (hn : NoShortCollision (fun e => point (right e) - point (left e)) (collisionSize n d) F) :
    d * F.card ≤ (d + 1) * W.card := by
  classical
  induction F using Finset.strongInductionOn generalizing W
  rename_i F ih
  rcases F.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp
  let root := left e
  let B := ball left right F root
  let f := fun i => (internal left right F (B i)).card
  have hmono : Monotone f := by
    intro i j hij
    apply Finset.card_le_card
    intro a ha
    obtain ⟨haF, haL, haR⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨haF, ball_mono left right F root hij haL,
      ball_mono left right F root hij haR⟩
  have he₀ : e ∈ incident left right F (B 0) :=
    Finset.mem_filter.mpr ⟨he, Or.inl (root_mem_ball left right F root 0)⟩
  have h₁ : 1 ≤ f 1 := Finset.one_le_card.mpr
    ⟨e, incident_subset_internal_succ left right F root 0 he₀⟩
  have hb (i : ℕ) : f i ≤ n := (Finset.card_filter_le _ _).trans hFn
  obtain ⟨i, _, hir, hslow⟩ := slowGrowth f hd hmono h₁ hb
  let I := incident left right F (B i)
  let F' := F \ I
  have hB : B i ⊆ W := ball_subset left right F root (hW e he).1 hW i
  have hI : I ⊆ F := Finset.filter_subset _ _
  have hF' : F' ⊆ F := Finset.sdiff_subset
  have heI : e ∈ I := Finset.mem_filter.mpr ⟨he, Or.inl (root_mem_ball left right F root i)⟩
  have hss : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hF', fun heq =>
    (Finset.mem_sdiff.mp (heq ▸ he : e ∈ F')).2 heI⟩
  have hW' (a : E) (ha : a ∈ F') : left a ∈ W \ B i ∧ right a ∈ W \ B i := by
    have ⟨haF, haI⟩ := Finset.mem_sdiff.mp ha
    have ⟨haL, haR⟩ := hW a haF
    exact ⟨Finset.mem_sdiff.mpr ⟨haL, fun hh => haI (Finset.mem_filter.mpr ⟨haF, Or.inl hh⟩)⟩,
      Finset.mem_sdiff.mpr ⟨haR, fun hh => haI (Finset.mem_filter.mpr ⟨haF, Or.inr hh⟩)⟩⟩
  have hsmall : f i ≤ (B i).card := internal_card_le left right F root point hn (by
    unfold collisionSize
    omega)
  have hcost : d * I.card ≤ (d + 1) * (B i).card := calc
    _ ≤ d * f (i + 1) := Nat.mul_le_mul_left _
      (Finset.card_le_card (incident_subset_internal_succ left right F root i))
    _ ≤ (d + 1) * f i := hslow
    _ ≤ _ := Nat.mul_le_mul_left _ hsmall
  have hrec := ih F' hss (W \ B i) ((Finset.card_le_card hF').trans hFn) hW' (hn.mono hF')
  have heq : F'.card + I.card = F.card := Finset.card_sdiff_add_card_eq_card hI
  have hweq : (W \ B i).card + (B i).card = W.card := Finset.card_sdiff_add_card_eq_card hB
  rw [← heq, ← hweq, Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add hrec hcost

/-! ## Removing short relations -/

/-- Removing one collision doubles the number of subsets of the starting set
with the same total weight. Disjointness comes from removing its entire support. -/
private theorem thin {E G : Type*} [AddCommMonoid G]
    (weight : E → G) (k : ℕ) (F : Finset E) :
    ∃ R ⊆ F, ∃ (b : ℕ) (C : Finset (Finset E)) (w : G),
      NoShortCollision weight k R ∧ F.card ≤ R.card + k * b ∧ C.card = 2 ^ b ∧
      ∀ U ∈ C, U ⊆ F ∧ (∑ e ∈ U, weight e) = w := by
  classical
  induction F using Finset.strongInductionOn
  rename_i F ih
  by_cases hc : ∃ S T : Finset E, S ⊆ F ∧ T ⊆ F ∧ S.card + T.card ≤ k ∧
      (∑ e ∈ S, weight e) = (∑ e ∈ T, weight e) ∧ S ≠ T
  · obtain ⟨S, T, hS, hT, hSTsize, hST, hne⟩ := hc
    let D := S ∪ T
    let F' := F \ D
    have hD : D ⊆ F := Finset.union_subset hS hT
    have hDne : D.Nonempty := by
      by_contra h
      have hd : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have hS' : S ⊆ ∅ := hd ▸ (Finset.subset_union_left : S ⊆ D)
      have hT' : T ⊆ ∅ := hd ▸ (Finset.subset_union_right : T ⊆ D)
      exact hne ((Finset.subset_empty.mp hS').trans (Finset.subset_empty.mp hT').symm)
    have hF' : F' ⊆ F := Finset.sdiff_subset
    have hlt : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hF', fun h => by
      obtain ⟨e, he⟩ := hDne
      exact (Finset.mem_sdiff.mp (h ▸ hD he : e ∈ F')).2 he⟩
    obtain ⟨R, hR, b, C, w, hn, hb, hcard, hC⟩ := ih F' hlt
    have lift_sub {U : Finset E} (hU : U ∈ C) : U ⊆ F' := (hC U hU).1
    have lift_disj {X U : Finset E} (hX : X ⊆ D) (hU : U ∈ C) : Disjoint X U :=
      Finset.disjoint_left.mpr fun e heX heU =>
        (Finset.mem_sdiff.mp (lift_sub hU heU)).2 (hX heX)
    have cut_out {X U : Finset E} (hX : X ⊆ D) (hU : U ∈ C) : (X ∪ U) ∩ D = X := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨heX | heU, heD⟩
        · exact heX
        · exact ((Finset.mem_sdiff.mp (lift_sub hU heU)).2 heD).elim
      · exact fun heX => ⟨Or.inl heX, hX heX⟩
    have cut_in (X : Finset E) (hX : X ⊆ D) {U : Finset E} (hU : U ∈ C) :
        (X ∪ U) \ D = U := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨heX | heU, heD⟩
        · exact (heD (hX heX)).elim
        · exact heU
      · exact fun heU => ⟨Or.inr heU, (Finset.mem_sdiff.mp (lift_sub hU heU)).2⟩
    let extend (X : Finset E) := C.image (fun U => X ∪ U)
    have ext_card (X : Finset E) (hX : X ⊆ D) : (extend X).card = C.card := by
      apply Finset.card_image_of_injOn
      intro U hU V hV heq
      exact (cut_in X hX hU).symm.trans ((congrArg (· \ D) heq).trans (cut_in X hX hV))
    have hSD : S ⊆ D := Finset.subset_union_left
    have hTD : T ⊆ D := Finset.subset_union_right
    have hdisj : Disjoint (extend S) (extend T) := by
      apply Finset.disjoint_left.mpr
      intro U h1 h2
      obtain ⟨X, hX, hEqX⟩ := Finset.mem_image.mp h1
      obtain ⟨Y, hY, hEqY⟩ := Finset.mem_image.mp h2
      exact hne ((cut_out hSD hX).symm.trans
        ((congrArg (· ∩ D) (hEqX.trans hEqY.symm)).trans (cut_out hTD hY)))
    have ext_spec {X U : Finset E} (hX : X ⊆ D) (hU : U ∈ extend X) :
        U ⊆ F ∧ (∑ e ∈ U, weight e) = (∑ e ∈ X, weight e) + w := by
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hU
      exact ⟨Finset.union_subset (hX.trans hD) ((lift_sub hY).trans hF'), by
        rw [Finset.sum_union (lift_disj hX hY), (hC Y hY).2]⟩
    refine ⟨R, hR.trans hF', b + 1, extend S ∪ extend T, (∑ e ∈ S, weight e) + w,
      hn, ?_, ?_, ?_⟩
    · have hcost : D.card ≤ k := (Finset.card_union_le S T).trans hSTsize
      have hcount : F'.card + D.card = F.card := Finset.card_sdiff_add_card_eq_card hD
      rw [Nat.mul_succ]
      omega
    · rw [Finset.card_union_of_disjoint hdisj, ext_card S hSD, ext_card T hTD,
        hcard, pow_succ']
      omega
    · intro U hU
      rcases Finset.mem_union.mp hU with hU | hU
      · exact ext_spec hSD hU
      · rw [hST]
        exact ext_spec hTD hU
  · refine ⟨F, Finset.Subset.rfl, 0, {∅}, 0, ?_, by simp, by simp, ?_⟩
    · intro S T hS hT hsize heq
      by_contra h
      exact hc ⟨S, T, hS, hT, hsize, heq, h⟩
    · intro U hU
      obtain rfl := Finset.mem_singleton.mp hU
      simp

/-! ## Prime factors and valuation fibres -/

private noncomputable def takeFactor (n a : ℕ) : ℕ := by
  classical
  exact if h : ∃ p, p.Prime ∧ n < p ^ 3 ∧ p ∣ a then h.choose else 1

private theorem takeFactor_spec (n a : ℕ) : takeFactor n a ∣ a ∧
    (takeFactor n a = 1 ∨ (takeFactor n a).Prime ∧ n < (takeFactor n a) ^ 3) := by
  classical
  unfold takeFactor
  split_ifs with h
  · exact ⟨h.choose_spec.2.2, Or.inr ⟨h.choose_spec.1, h.choose_spec.2.1⟩⟩
  · exact ⟨one_dvd _, Or.inl rfl⟩

private theorem takeFactor_ne_one {n a t : ℕ} (ht : t.Prime) (hnt : n < t ^ 3)
    (hd : t ∣ a) : takeFactor n a ≠ 1 := by
  classical
  have h : ∃ p, p.Prime ∧ n < p ^ 3 ∧ p ∣ a := ⟨t, ht, hnt, hd⟩
  simpa [takeFactor, h] using h.choose_spec.1.ne_one

private noncomputable def first (n a : ℕ) : ℕ := takeFactor n a

private noncomputable def second (n a : ℕ) : ℕ := takeFactor n (a / first n a)

private noncomputable def leftFactor (n a : ℕ) : ℕ := max (first n a) (second n a)

private noncomputable def rightFactor (n a : ℕ) : ℕ := min (first n a) (second n a)

/-- Removing the first two factors above the cube-root threshold leaves no such
prime in the cofactor. Either of the factors may be the dummy vertex `1`. -/
private theorem twoFactors {n a : ℕ} (ha : 0 < a) (han : a ≤ n) :
    (leftFactor n a = 1 ∨ (leftFactor n a).Prime) ∧
    (rightFactor n a = 1 ∨ (rightFactor n a).Prime) ∧
    ∃ r > 0, a = leftFactor n a * rightFactor n a * r ∧
      ∀ t : ℕ, t.Prime → n < t ^ 3 → ¬t ∣ r := by
  let p := first n a
  let q := second n a
  let r := a / p / q
  have hp : p ∣ a ∧ (p = 1 ∨ p.Prime ∧ n < p ^ 3) := takeFactor_spec n a
  have hq : q ∣ a / p ∧ (q = 1 ∨ q.Prime ∧ n < q ^ 3) := takeFactor_spec n (a / p)
  have hqr : a / p = q * r := (Nat.mul_div_cancel' hq.1).symm
  have hpqr : a = p * q * r := by
    calc
      a = p * (a / p) := (Nat.mul_div_cancel' hp.1).symm
      _ = p * (q * r) := congrArg (p * ·) hqr
      _ = _ := (Nat.mul_assoc _ _ _).symm
  have hr : 0 < r := Nat.pos_of_ne_zero fun hz => by
    rw [hz, Nat.mul_zero] at hpqr
    exact ha.ne' hpqr
  have htnd (t : ℕ) (ht : t.Prime) (hnt : n < t ^ 3) (htr : t ∣ r) : False := by
    have htq : t ∣ a / p := hqr ▸ dvd_mul_of_dvd_right htr q
    have hta : t ∣ a := hpqr ▸ dvd_mul_of_dvd_right htr (p * q)
    have hpne : p ≠ 1 := takeFactor_ne_one ht hnt hta
    have hqne : q ≠ 1 := takeFactor_ne_one ht hnt htq
    have hp3 := (hp.2.resolve_left hpne).2
    have hq3 := (hq.2.resolve_left hqne).2
    have hpt : p * q * t ≤ n := (Nat.le_of_dvd ha
      (hpqr ▸ Nat.mul_dvd_mul_left (p * q) htr)).trans han
    apply (not_lt_of_ge (Nat.pow_le_pow_left hpt 3))
    rw [mul_pow, mul_pow]
    have hn : 0 < n := ha.trans_le han
    rw [pow_succ, Nat.pow_two]
    exact Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le hp3 hq3.le (hn.trans hq3)) hnt.le (hn.trans hnt)
  have hps := hp.2.imp_right And.left
  have hqs := hq.2.imp_right And.left
  change (max p q = 1 ∨ (max p q).Prime) ∧ (min p q = 1 ∨ (min p q).Prime) ∧ _
  change _ ∧ _ ∧ ∃ r > 0, a = max p q * min p q * r ∧ _
  rcases le_total p q with hpq | hqp
  · simpa only [max_eq_right hpq, min_eq_left hpq, Nat.mul_comm q p] using
      And.intro hqs (And.intro hps ⟨r, hr, hpqr, htnd⟩)
  · simpa only [max_eq_left hqp, min_eq_right hqp] using
      And.intro hps (And.intro hqs ⟨r, hr, hpqr, htnd⟩)

private theorem endpoint_bounds {n a : ℕ} (ha : 0 < a) (han : a ≤ n) :
    leftFactor n a ∈ insert 1 (Nat.primesLE n) ∧
    rightFactor n a ∈ insert 1 (Nat.primesLE n.sqrt) := by
  obtain ⟨hL, hR, r, hr, heq, _⟩ := twoFactors ha han
  have leq : rightFactor n a ≤ leftFactor n a := min_le_max
  have hLp : 0 < leftFactor n a := hL.elim (by omega) Nat.Prime.pos
  have hRp : 0 < rightFactor n a := hR.elim (by omega) Nat.Prime.pos
  have hprod : leftFactor n a * rightFactor n a ≤ a := by
    exact Nat.le_of_dvd ha ⟨r, heq⟩
  have hLle : leftFactor n a ≤ n := (Nat.le_mul_of_pos_right _ hRp).trans (hprod.trans han)
  have hRs : rightFactor n a ≤ n.sqrt := Nat.le_sqrt.mpr
    ((Nat.mul_le_mul_right _ leq).trans (hprod.trans han))
  exact ⟨Finset.mem_insert.mpr (hL.imp_right fun h => Nat.mem_primesLE.mpr ⟨hLle, h⟩),
    Finset.mem_insert.mpr (hR.imp_right fun h => Nat.mem_primesLE.mpr ⟨hRs, h⟩)⟩

private def vertexWeight (q : ℕ) : ℕ → ℤ := fun p => (q.factorization p : ℤ)

private noncomputable def highWeight (n a : ℕ) : ℕ → ℤ :=
  vertexWeight (leftFactor n a) + vertexWeight (rightFactor n a)

private theorem highWeight_apply {n a t : ℕ} (ha : 0 < a) (han : a ≤ n)
    (ht : t.Prime) (hnt : n < t ^ 3) : highWeight n a t = (a.factorization t : ℤ) := by
  obtain ⟨hL, hR, r, hr, heq, htnd⟩ := twoFactors ha han
  have hLp : leftFactor n a ≠ 0 := hL.elim (by omega) Nat.Prime.ne_zero
  have hRp : rightFactor n a ≠ 0 := hR.elim (by omega) Nat.Prime.ne_zero
  conv_rhs => rw [heq]
  rw [Nat.factorization_mul (mul_ne_zero hLp hRp) hr.ne', Nat.factorization_mul hLp hRp]
  simp [highWeight, vertexWeight, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (htnd t ht hnt)]

private def smallPrimes (n : ℕ) : Finset ℕ := (Nat.primesLE n).filter fun p => p ^ 3 ≤ n

private theorem subsetFactors_ne_zero {n : ℕ} {U : Finset ℕ} (hU : U ⊆ Finset.Icc 1 n) :
    ∀ a ∈ U, a ≠ 0 := by
  intro a ha
  have := (Finset.mem_Icc.mp (hU ha)).1
  omega

/-- A fibre of the large-prime valuation vector is encoded by the valuations at
small primes. Each such valuation is at most `n²`. -/
private theorem fibre_card {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n)
    (hDistinct : HasDistinctSubsetProducts A) {C : Finset (Finset ℕ)} {w : ℕ → ℤ}
    (hC : ∀ U ∈ C, U ⊆ A ∧ (∑ a ∈ U, highWeight n a) = w) :
    C.card ≤ (n * n + 1) ^ (smallPrimes n).card := by
  classical
  have hbound (U : C) (p : ℕ) : (∏ a ∈ (U : Finset ℕ), a).factorization p < n * n + 1 := by
    have hU := (hC U U.property).1.trans hA
    have hcard : (U : Finset ℕ).card ≤ n := by
      simpa using Finset.card_le_card hU
    rw [Nat.factorization_prod_apply (subsetFactors_ne_zero hU)]
    exact Nat.lt_succ_of_le (calc
      _ ≤ ∑ _a ∈ (U : Finset ℕ), n := Finset.sum_le_sum fun a ha =>
        (Nat.factorization_lt p (subsetFactors_ne_zero hU a ha)).le.trans
          (Finset.mem_Icc.mp (hU ha)).2
      _ = (U : Finset ℕ).card * n := by simp
      _ ≤ n * n := Nat.mul_le_mul_right _ hcard)
  let encode (U : C) (p : smallPrimes n) : Fin (n * n + 1) :=
    ⟨(∏ a ∈ (U : Finset ℕ), a).factorization p, hbound U p⟩
  have hencode : Function.Injective encode := by
    intro U V he
    have hU := (hC U U.property).1
    have hV := (hC V V.property).1
    have spos := subsetFactors_ne_zero (hU.trans hA)
    have tpos := subsetFactors_ne_zero (hV.trans hA)
    apply Subtype.ext
    apply hDistinct _ hU _ hV
    apply Nat.eq_of_factorization_eq (Finset.prod_ne_zero_iff.mpr spos)
      (Finset.prod_ne_zero_iff.mpr tpos)
    intro p
    by_cases hp : p.Prime
    · by_cases hsmall : p ^ 3 ≤ n
      · have hpn : p ≤ n := (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans hsmall
        let q : smallPrimes n :=
          ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn, hp⟩, hsmall⟩⟩
        exact congrArg Fin.val (congrFun he q)
      · have weight_prod (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 n) :
            ((∏ a ∈ T, a).factorization p : ℤ) = (∑ a ∈ T, highWeight n a) p := by
          rw [Nat.factorization_prod_apply (subsetFactors_ne_zero hT), Nat.cast_sum,
            Finset.sum_apply]
          apply Finset.sum_congr rfl
          intro a ha
          have ham := Finset.mem_Icc.mp (hT ha)
          exact (highWeight_apply (by omega) ham.2 hp (Nat.lt_of_not_ge hsmall)).symm
        exact Int.ofNat_inj.mp (by rw [weight_prod _ (hU.trans hA), weight_prod _ (hV.trans hA),
          (hC U U.property).2, (hC V V.property).2])
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective encode hencode

private theorem fibre_bit_bound (n : ℕ) :
    (n * n + 1) ^ (smallPrimes n).card ≤ 2 ^ (2 * (n.log2 + 1) * (smallPrimes n).card) := by
  rw [pow_mul, Nat.mul_comm 2 (n.log2 + 1), pow_mul]
  apply Nat.pow_le_pow_left _ _
  have hn := Nat.lt_log2_self (n := n)
  have hh : n * n < 2 ^ (n.log2 + 1) * 2 ^ (n.log2 + 1) := by
    exact Nat.mul_lt_mul_of_lt_of_le hn hn.le (Nat.two_pow_pos _)
  rw [Nat.pow_two]
  omega

/-! ## The finite estimate and its asymptotics -/

/-- Splitting the vertices into the larger and smaller factor positions makes
all the edge data bipartite, including squares and dummy vertices. All left
vertices of degree at most one pay for themselves. Those of degree at least
two are controlled by twice counting their edges. -/
private theorem prime_graph_bound {n d : ℕ} {R : Finset ℕ} (hd : 3 ≤ d)
    (hR : R ⊆ Finset.Icc 1 n) (hn : NoShortCollision (highWeight n) (collisionSize n d) R) :
    (R.card : ℝ) ≤ n.primeCounting + n.sqrt.primeCounting + 2 +
      3 * ((n.sqrt : ℝ) + 1) / d := by
  classical
  let L := insert 1 (Nat.primesLE n)
  let M := insert 1 (Nat.primesLE n.sqrt)
  let l := leftFactor n
  let r := rightFactor n
  let Q := L.filter fun p => 2 ≤ (R.filter fun a => l a = p).card
  let F := R.filter fun a => l a ∈ Q
  have hQ : Q ⊆ L := Finset.filter_subset _ _
  have hF : F ⊆ R := Finset.filter_subset _ _
  have hends (a : ℕ) (ha : a ∈ R) : l a ∈ L ∧ r a ∈ M := by
    have h := Finset.mem_Icc.mp (hR ha)
    exact endpoint_bounds (by omega) h.2
  have hlost : (R \ F).card ≤ (L \ Q).card := by
    apply Finset.card_le_card_of_injOn l
    · intro a ha
      have ⟨haR, haF⟩ := Finset.mem_sdiff.mp ha
      exact Finset.mem_sdiff.mpr ⟨(hends a haR).1, fun h => haF (Finset.mem_filter.mpr ⟨haR, h⟩)⟩
    · intro a ha b hb hab
      have ⟨haR, haF⟩ := Finset.mem_sdiff.mp ha
      have hbR := (Finset.mem_sdiff.mp hb).1
      by_contra hne
      have hlt : 1 < (R.filter fun e => l e = l a).card := Finset.one_lt_card.mpr
        ⟨a, Finset.mem_filter.mpr ⟨haR, rfl⟩, b, Finset.mem_filter.mpr ⟨hbR, hab.symm⟩, hne⟩
      have hq : l a ∈ Q := Finset.mem_filter.mpr ⟨(hends a haR).1, by omega⟩
      exact haF (Finset.mem_filter.mpr ⟨haR, hq⟩)
  have hfibre {p : ℕ} (hp : p ∈ Q) :
      F.filter (fun e => l e = p) = R.filter (fun e => l e = p) := by
    ext a
    simp only [F, Finset.mem_filter]
    exact ⟨fun ⟨⟨ha, _⟩, h⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨⟨ha, h.symm ▸ hp⟩, h⟩⟩
  have hfibres : 2 * Q.card ≤ F.card := calc
    _ = ∑ _p ∈ Q, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ Q, (F.filter fun a => l a = p).card := Finset.sum_le_sum fun p hp => by
      rw [hfibre hp]
      exact (Finset.mem_filter.mp hp).2
    _ = _ := (Finset.card_eq_sum_card_fiberwise fun a ha => (Finset.mem_filter.mp ha).2).symm
  let left : ℕ → ℕ ⊕ ℕ := Sum.inl ∘ l
  let right : ℕ → ℕ ⊕ ℕ := Sum.inr ∘ r
  let point : ℕ ⊕ ℕ → ℕ → ℤ := Sum.elim (fun p => -vertexWeight p) vertexWeight
  have hw : (fun e => point (right e) - point (left e)) = highWeight n := by
    funext e
    simp [left, right, point, highWeight, l, r, sub_neg_eq_add, add_comm]
  have hFn : F.card ≤ n := (Finset.card_le_card (hF.trans hR)).trans (by simp)
  have hcount := sparse_edges left right point (by omega : 0 < d) F (Q.disjSum M) hFn
    (fun a ha => ⟨Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mp ha).2,
      Finset.inr_mem_disjSum.mpr (hends a (hF ha)).2⟩) (hw ▸ hn.mono hF)
  rw [Finset.card_disjSum] at hcount
  have hcounts : R.card + Q.card ≤ F.card + L.card := by
    have hr := Finset.card_sdiff_add_card_eq_card hF
    have hl := Finset.card_sdiff_add_card_eq_card hQ
    omega
  have card_with_dummy (b : ℕ) : (insert 1 (Nat.primesLE b)).card = b.primeCounting + 1 := by
    have hnot : 1 ∉ Nat.primesLE b := fun h => Nat.not_prime_one (Nat.prime_of_mem_primesLE h)
    rw [Finset.card_insert_of_notMem hnot, Nat.primesLE_card_eq_primeCounting]
  have hMcard : M.card = n.sqrt.primeCounting + 1 := card_with_dummy _
  have hsmallM : M.card ≤ n.sqrt + 1 := by
    rw [hMcard, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
    have hh := Finset.card_filter_le (Finset.Icc 1 n.sqrt) Nat.Prime
    simp at hh
    omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hposD : (0 : ℝ) < d := by linarith
  have htwo : 2 * (Q.card : ℝ) ≤ F.card := by exact_mod_cast hfibres
  have hcountR : (d : ℝ) * F.card ≤ (d + 1) * ((Q.card : ℝ) + M.card) := by exact_mod_cast hcount
  have hQa : (d - 1 : ℝ) * Q.card ≤ (d + 1) * M.card := by
    have hh := mul_le_mul_of_nonneg_left htwo hposD.le
    linarith only [hcountR, hh]
  have hQb : (Q.card : ℝ) ≤ 2 * M.card := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < d - 1 by linarith)
    calc
      _ ≤ (d + 1) * (M.card : ℝ) := hQa
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (show (d + 1 : ℝ) ≤ 2 * (d - 1) by linarith)
          (show 0 ≤ (M.card : ℝ) by positivity)
        linarith only [hh]
  have hE : (F.card : ℝ) - Q.card - M.card ≤ 3 * (M.card : ℝ) / d := by
    apply (le_div_iff₀ hposD).mpr
    linarith only [hcountR, hQb]
  have hcast : (R.card : ℝ) + Q.card ≤ F.card + L.card := by exact_mod_cast hcounts
  have hLcard : (L.card : ℝ) = (n.primeCounting : ℝ) + 1 := by
    exact_mod_cast card_with_dummy n
  rw [hLcard] at hcast
  have hMk : (M.card : ℝ) = (n.sqrt.primeCounting : ℝ) + 1 := by exact_mod_cast hMcard
  have hMle : (M.card : ℝ) ≤ (n.sqrt : ℝ) + 1 := by exact_mod_cast hsmallM
  have herr : 3 * (M.card : ℝ) / d ≤ 3 * ((n.sqrt : ℝ) + 1) / d := by gcongr
  linarith only [hcast, hE, hMk, herr]

private def packingCost (n d : ℕ) : ℕ :=
  collisionSize n d * (2 * (n.log2 + 1) * (smallPrimes n).card)

private theorem finite_bound {n d : ℕ} {A : Finset ℕ} (hd : 3 ≤ d)
    (hA : A ⊆ Finset.Icc 1 n) (hD : HasDistinctSubsetProducts A) :
    (A.card : ℝ) ≤ n.primeCounting + n.sqrt.primeCounting +
      (2 + 3 * ((n.sqrt : ℝ) + 1) / d + packingCost n d) := by
  obtain ⟨R, hR, b, C, w, hn, hcost, hcard, hC⟩ := thin (highWeight n) (collisionSize n d) A
  have hc := (fibre_card hA hD hC).trans (fibre_bit_bound n)
  rw [hcard, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hc
  have hbd : A.card ≤ R.card + packingCost n d :=
    hcost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)
  have hadd : (A.card : ℝ) ≤ R.card + packingCost n d := by exact_mod_cast hbd
  have hp := prime_graph_bound hd (hR.trans hA) hn
  linarith only [hadd, hp]

private def densityParameter (n : ℕ) : ℕ := (n.log2 + 3) ^ 2

private theorem log_comparison {n : ℕ} (hn : 0 < n) :
    (n.log2 : ℝ) ≤ 2 * Real.log n ∧ Real.log n ≤ (n.log2 : ℝ) + 1 := by
  have hlo : (2 : ℝ) ^ n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le hn.ne'
  have hhi : (n : ℝ) < (2 : ℝ) ^ (n.log2 + 1) := by exact_mod_cast Nat.lt_log2_self (n := n)
  have hlo' := Real.log_le_log (by positivity) hlo
  have hhi' := Real.log_le_log (by exact_mod_cast hn) hhi.le
  rw [Real.log_pow] at hlo' hhi'
  push_cast at hhi'
  have h1 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hh
    exact hh
  have hh : (1 / 2 : ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num) using 1
    norm_num
  have hn0 : 0 ≤ (n.log2 : ℝ) := by positivity
  constructor
  · have hh' := mul_le_mul_of_nonneg_left hh hn0
    linarith only [hh', hlo']
  · have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n.log2 : ℝ) + 1 by positivity)
    linarith only [h1', hhi']

private theorem small_primes_card (n : ℕ) :
    ((smallPrimes n).card : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) + 1 := by
  let z := (n : ℝ) ^ (1 / 3 : ℝ)
  have hsub : smallPrimes n ⊆ Finset.range (⌊z⌋₊ + 1) := by
    intro p hp
    have hp3 : (p : ℝ) ^ (3 : ℕ) ≤ n := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hpr : (p : ℝ) ≤ z := calc
      (p : ℝ) = ((p : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity), show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
          Real.rpow_one]
      _ ≤ z := Real.rpow_le_rpow (by positivity) hp3 (by norm_num)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpr))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hcast : ((smallPrimes n).card : ℝ) ≤ (⌊z⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  exact hcast.trans (add_le_add_left (Nat.floor_le (show 0 ≤ z by positivity)) 1)

/-- Polynomial powers of `log n` are harmless in the collision cost; the other
error is smaller than `√n / log n` because the density parameter is quadratic
in `log₂ n`. -/
private theorem error_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, 2 + 3 * ((n.sqrt : ℝ) + 1) / densityParameter n +
      packingCost n (densityParameter n) ≤ ε * Real.sqrt n / Real.log n := by
  have hncast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hLogs := (Real.tendsto_log_atTop.comp hncast).eventually_ge_atTop (max 1 (12 / ε))
  have hGrowth := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 60 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hPowers := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).comp
    hncast).eventually_ge_atTop (3700 / ε)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hLogs, hncast.eventually hGrowth,
    hPowers] with n hn hlog hsmall hlarge
  let x : ℝ := n
  let y := x ^ (1 / 60 : ℝ)
  let d := densityParameter n
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hy : 1 ≤ y := Real.one_le_rpow hx (by norm_num)
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  change max 1 (12 / ε) ≤ Real.log x at hlog
  have hlog1 : 1 ≤ Real.log x := (le_max_left _ _).trans hlog
  have hlogPos : 0 < Real.log x := zero_lt_one.trans_le hlog1
  have hlogY : Real.log x ≤ y := by
    change ‖Real.log x‖ ≤ (1 : ℝ) * ‖y‖ at hsmall
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlogPos.le, abs_of_nonneg hy0, one_mul] using hsmall
  have hpow (k : ℕ) : y ^ k = x ^ ((k : ℝ) * (1 / 60)) := by
    change (x ^ (1 / 60 : ℝ)) ^ k = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, mul_comm]
  have hy20 : y ^ 20 = x ^ (1 / 3 : ℝ) := by rw [hpow]; norm_num
  have hy30 : y ^ 30 = Real.sqrt x := by rw [hpow, Real.sqrt_eq_rpow]; norm_num
  have hy5 : y ^ 5 = x ^ (1 / 12 : ℝ) := by rw [hpow]; norm_num
  have hnlog := log_comparison (show 0 < n by omega)
  have hlog₂ : (n.log2 : ℝ) ≤ 2 * y := hnlog.1.trans (by gcongr)
  have hbase : (n.log2 : ℝ) + 3 ≤ 5 * y := by linarith only [hy, hlog₂]
  have hdUpper : (d : ℝ) ≤ 25 * y ^ 2 := by
    change (↑((n.log2 + 3) ^ 2 : ℕ) : ℝ) ≤ 25 * y ^ 2
    push_cast
    calc
      _ ≤ (5 * y) ^ 2 := by gcongr
      _ = _ := by ring
  have hlogs : (n.log2 : ℝ) + 1 ≤ 3 * y := by linarith only [hy, hlog₂]
  have hpoly (k : ℕ) : 1 ≤ y ^ k := one_le_pow₀ hy
  have hcsmall : ((smallPrimes n).card : ℝ) ≤ 2 * y ^ 20 := by
    have h := small_primes_card n
    rw [← hy20] at h
    linarith only [h, hpoly 20]
  have hcRad : (collisionSize n d : ℝ) ≤ 154 * y ^ 3 := by
    unfold collisionSize ballRadius
    push_cast
    calc
      _ ≤ 2 * (1 + 25 * y ^ 2 * (3 * y) + 1) := by gcongr
      _ = 4 + 150 * y ^ 3 := by ring
      _ ≤ _ := by linarith only [hpoly 3]
  have hcPow : (packingCost n d : ℝ) ≤ 1848 * y ^ 24 := by
    unfold packingCost
    push_cast
    calc
      _ ≤ (154 * y ^ 3) * (2 * (3 * y) * (2 * y ^ 20)) := by gcongr
      _ = _ := by ring
  have hpack : (2 + (packingCost n d : ℝ)) * Real.log x ≤ (ε / 2) * Real.sqrt x := by
    have h₅ : 3700 / ε ≤ y ^ 5 := by simpa [hy5, x] using hlarge
    have hcoeff : 1850 ≤ (ε / 2) * y ^ 5 := by
      have hh := (div_le_iff₀ hε).mp h₅
      linarith only [hh]
    calc
      _ ≤ (2 + 1848 * y ^ 24) * y := by gcongr
      _ ≤ (1850 * y ^ 24) * y := by
        apply mul_le_mul_of_nonneg_right _ hy0
        linarith only [hpoly 24]
      _ = 1850 * y ^ 25 := by ring
      _ ≤ ((ε / 2) * y ^ 5) * y ^ 25 := by gcongr
      _ = _ := by rw [← hy30]; ring
  have hsqrt : (n.sqrt : ℝ) ≤ Real.sqrt x := (Real.le_sqrt (by positivity) hx0).mpr (by
    change (n.sqrt : ℝ) ^ (2 : ℕ) ≤ (n : ℝ)
    exact_mod_cast Nat.sqrt_le' n)
  have hsqrt1 : 1 ≤ Real.sqrt x := hy30 ▸ hpoly 30
  have hlow : Real.log x ^ 2 ≤ (d : ℝ) := by
    change Real.log x ^ 2 ≤ (↑((n.log2 + 3) ^ 2 : ℕ) : ℝ)
    push_cast
    gcongr
    linarith only [hnlog.2]
  have hden : 0 < (d : ℝ) := (pow_pos hlogPos 2).trans_le hlow
  have hdense : (3 * ((n.sqrt : ℝ) + 1) / d) * Real.log x ≤ (ε / 2) * Real.sqrt x := calc
    _ ≤ (6 * Real.sqrt x / Real.log x ^ 2) * Real.log x := by
      have hnum : 3 * ((n.sqrt : ℝ) + 1) ≤ 6 * Real.sqrt x := by linarith only [hsqrt, hsqrt1]
      gcongr
    _ = (6 / Real.log x) * Real.sqrt x := by field_simp
    _ ≤ _ := by
      have hεlog := (div_le_iff₀ hε).mp ((le_max_right (1 : ℝ) (12 / ε)).trans hlog)
      have hcoef : 6 / Real.log x ≤ ε / 2 := by
        apply (div_le_iff₀ hlogPos).mpr
        linarith only [hεlog]
      exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
  apply (le_div_iff₀ hlogPos).mpr
  change (2 + 3 * ((n.sqrt : ℝ) + 1) / d + packingCost n d) * Real.log x ≤ ε * Real.sqrt x
  linarith only [hpack, hdense]

/-- The upper bound in Erdős Problem 795. The prime-factor and valuation arguments
follow R. Raghavan, *Sharp Bounds for Sets with Distinct Subset Products*, arXiv:2501.02695v1,
Theorems 2.7 and 1.3. Here the prime-factor graph uses separate copies for the larger and
smaller factor positions, so no separate treatment of odd cycles or prime squares is needed. -/
public theorem distinctSubsetProductsBound_holds : distinctSubsetProductsBound := by
  intro ε hε
  filter_upwards [error_eventually ε hε] with n hn A hA hD
  have hd : 3 ≤ densityParameter n := by
    unfold densityParameter
    have hk : 3 ≤ n.log2 + 3 := by omega
    exact (show 3 ≤ (3 : ℕ) ^ 2 by decide).trans (Nat.pow_le_pow_left hk 2)
  have h := finite_bound hd hA hD
  exact h.trans (add_le_add_right hn _)

end MathlibExt.NumberTheory.DistinctSubsetProductsErdosProblem795Wanted
