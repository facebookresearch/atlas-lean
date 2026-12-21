/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RandomSubset
public import MathlibExt.Probability.Distributions.Gumbel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Root reachability in an ordered random graph

Orient the independent edges on labels $0,\ldots,n$ from the smaller label toward the
larger. Let $D$ count the labels not reachable from zero, and let $M$ be the largest
source label. Then $D$ and $M$ have the same distribution, although they need not
coincide on a single graph. Their CDF at $d$ is $\prod_{d<j\le n}(1-q^j)$, where
$q=1-p$. The proof works also at $p=0$ and $p=1$.

For the source statistic the new column must contain at least one edge if its label
exceeds $d$. For the deficit, the column must contain an edge *from the old reached
set* to avoid a miss. Factoring the column law gives a miss probability $q^{N-d}$
given old deficit $d$ on $N$ vertices. Multiplication by the old atom explains the
common CDF and gives an explicit joint law for the old deficit and a new miss.

At fixed $0<p<1$, the deficit is tight. But label $N$ is missed with probability
asymptotic to $Nq^N$, and conditional on missing it the old deficit divided by $N$
tends to the uniform law on $[0,1]$. At decreasing edge density $p=1-e^{-\lambda}$,
center $\lambda D$ by $\log(1/\lambda)$. Its limiting CDF is standard Gumbel when
the scaled last label escapes to infinity; a finite upper limit $c$ instead gives
the Gumbel law conditioned to be at most $c$.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, authors' PDF dated
14 December 2026,
[§1.1, printed pp. 11–12](https://www.math.cmu.edu/~af1p/Book.pdf#page=21)
(the binomial random graph $G_{n,p}$), for the independent-edge graph model only. The
orientation, finite laws and limits are derived here. The sampling law is the base
`randomSubsetLaw`.
-/

open Finset Function Filter Topology MeasureTheory ProbabilityTheory unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset
namespace MathlibExt.Probability.OrderedRandomGraphRootDeficit

/-- **Possible increasing arcs.** A column indexed by $v$ contains one indicator for each
label strictly below $v$. There is exactly one trial per unordered pair.

Source: the independent edge model of Frieze–Karoński
(authors' PDF dated 14 December 2026)
[§1.1, printed pp. 11–12](https://www.math.cmu.edu/~af1p/Book.pdf#page=21), oriented by label
here. -/
public abbrev Edge (N : ℕ) := (v : Fin N) × Fin v.val

private abbrev W (N : ℕ) := Edge N → Bool

/-- **Directed adjacency.** An indicated edge points from its lower label to its higher
one, never in the reverse direction.

Source: deterministic orientation used here. -/
@[expose] public def arc {N} (w : Edge N → Bool) (u v : Fin N) :=
  ∃ h : u.val < v.val, w ⟨v, ⟨u.val, h⟩⟩ = true

/-- **Graph on the previous labels.** Discard only the column of the last vertex.

Source: sequential exposure of the binomial graph of
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=21). -/
@[expose] public def previous {N} (w : Edge (N + 1) → Bool) (e : Edge N) := w ⟨e.1.castSucc, e.2⟩

private def col {N} (w : W (N + 1)) (i : Fin N) := w ⟨Fin.last N, i⟩

private def castE (N : ℕ) : Fin N ↪ Fin (N + 1) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩

private def extend {N} (s : Finset (Fin N)) (c : Fin N → Bool) :=
  if ∃ i ∈ s, c i = true then insert (Fin.last N) (s.map (castE N)) else s.map (castE N)

/-- **Reached labels in increasing order.** Start with label zero. A new label is
reached precisely when it receives an edge from a previously reached label.

Source: derived here for the
[independent-edge model](https://www.math.cmu.edu/~af1p/Book.pdf#page=21). -/
@[expose] public def reached : (n : ℕ) → (Edge (n + 1) → Bool) → Finset (Fin (n + 1))
  | 0, _ =>
    {0}
  | n + 1, w =>
    if ∃ i ∈ reached n (previous w), w ⟨Fin.last (n + 1), i⟩ = true then
      insert (Fin.last (n + 1)) ((reached n (previous w)).map ⟨Fin.castSucc,
          Fin.castSucc_injective _⟩)
    else (reached n (previous w)).map ⟨Fin.castSucc, Fin.castSucc_injective _⟩

private lemma extend_eq {n} (w : W (n + 2)) :
    reached (n + 1) w = extend (reached n (previous w)) (col w) := rfl

private lemma cast_mem {N} {x : Fin N} {s : Finset (Fin N)} {c} :
    x.castSucc ∈ extend s c ↔ x ∈ s := by
  have h : x.castSucc ∈ s.map (castE N) ↔ x ∈ s := Finset.mem_map' (f := castE N)
  rw [extend]
  split_ifs <;> simp [h, Fin.castSucc_ne_last]

private lemma last_mem {N} {s : Finset (Fin N)} {c} :
    Fin.last N ∈ extend s c ↔ ∃ i ∈ s, c i = true := by
  have no : Fin.last N ∉ s.map (castE N) := by
    rintro he
    obtain ⟨i, _, eq⟩ := mem_map.mp he
    exact Fin.castSucc_ne_last i eq
  rw [extend]
  split_ifs with h <;> simp [h, no]

private lemma old_arc {N} (w : W (N + 1)) (i j : Fin N) :
    arc w i.castSucc j.castSucc ↔ arc (previous w) i j := Iff.rfl

private lemma path_restrict {N} {w : W (N + 1)} {i y : Fin (N +
    1)} (p : Relation.ReflTransGen (arc w) i y) (hi : i.val < N)
    (hy : y.val < N) : Relation.ReflTransGen (arc (previous w)) ⟨i.val, hi⟩ ⟨y.val, hy⟩ := by
  induction p with
  | refl =>
    exact .refl
  | tail path edge ih =>
    exact (ih (lt_trans edge.choose hy)).tail ⟨edge.choose, edge.choose_spec⟩

private lemma root_path : ∀ n (w : W (n + 1)) (v : Fin (n + 1)), v ∈ reached n w ↔
    Relation.ReflTransGen (arc w) 0 v
  | 0, w, v => by
    have e : v = 0 := Fin.ext (by have h := v.isLt; change v.val = 0; omega)
    subst v
    exact iff_of_true (mem_singleton_self _) .refl
  | n + 1, w, v => by
    rw [extend_eq]
    refine Fin.lastCases ?_ (fun i ↦ ?_) v
    · rw [last_mem]
      constructor
      · rintro ⟨i, hi, e⟩
        have path := (root_path n _ i).mp hi
        have lift := path.lift Fin.castSucc (fun _ _ h ↦ (old_arc w _ _).mpr h)
        exact lift.tail ⟨i.isLt, e⟩
      · intro h
        rcases h.cases_tail with eq | ⟨u, p, e⟩
        · have a := congrArg Fin.val eq
          simp at a
        · have lt : u.val < n + 1 := e.choose
          let i : Fin (n + 1) := ⟨u.val, lt⟩
          exact ⟨i, (root_path n _ i).mpr (path_restrict p (by simp) lt), e.choose_spec⟩
    · rw [cast_mem, root_path]
      exact ⟨fun p ↦ p.lift Fin.castSucc (fun _ _ h ↦ (old_arc w _ _).mpr h), fun p ↦
          path_restrict p (by simp) i.isLt⟩

/-- **Path interpretation of the reached set.** The root counts via a path of length zero.
All other witnesses are finite paths following strictly increasing, present arcs.

Source: derived here from the directed adjacency definition. -/
public theorem mem_reached {n} (w : Edge (n + 1) → Bool) (v) : v ∈ reached n w ↔
    Relation.ReflTransGen (arc w) 0 v := root_path n w v

/-- **Unreachable-vertex count.** The graph has labels $0,\ldots,n$, including its root.

Source: defined here for the oriented binomial graph. -/
@[expose] public def deficit (n : ℕ) (w : Edge (n + 1) → Bool) := n + 1 - (reached n w).card

private lemma size_bounds {n} (w : W (n + 1)) :
    0 < (reached n w).card ∧ (reached n w).card ≤ n + 1 :=
  ⟨Finset.card_pos.mpr ⟨0, (root_path n w 0).mpr .refl⟩, (card_le_univ _).trans_eq
      (Fintype.card_fin _)⟩

private lemma max_deficit {n} (w : W (n + 1)) : deficit n w ≤ n := by
  have h := size_bounds w
  unfold deficit
  omega

private def miss {n} (w : W (n + 2)) := ∀ i ∈ reached n (previous w), col w i = false

private instance instDecidableMiss {n} (w : W (n + 2)) : Decidable (miss w) := by
  unfold miss
  infer_instance

private lemma miss_iff {n} (w : W (n + 2)) : miss w ↔ Fin.last (n + 1) ∉ reached (n + 1) w := by
  rw [extend_eq, last_mem]
  simp [miss]

private lemma nextD {n} (w : W (n + 2)) :
    deficit (n + 1) w = deficit n (previous w) + (if miss w then 1 else 0) := by
  have no : Fin.last (n + 1) ∉ (reached n (previous w)).map (castE _) := by
    rintro he
    obtain ⟨i, _, eq⟩ := mem_map.mp he
    exact Fin.castSucc_ne_last i eq
  have le := (size_bounds (previous w)).2
  unfold deficit
  rw [extend_eq, extend]
  split_ifs with h m m
  · obtain ⟨i, mem, e⟩ := h
    have f := m i mem
    rw [e] at f
    contradiction
  · rw [card_insert_of_notMem no, card_map]
    omega
  · rw [card_map]
    omega
  · exact (m (fun i hi ↦ Bool.eq_false_iff.mpr (fun e ↦ h ⟨i, hi, e⟩))).elim

/-- **Last source label.** A source has no incoming edges. Vertex zero is always a
source and supplies the initial value.

Source: defined here for the increasing orientation. -/
@[expose] public def lastSource : (n : ℕ) → (Edge (n + 1) → Bool) → ℕ
  | 0, _ =>
    0
  | n + 1, w =>
    if ∀ i, w ⟨Fin.last (n + 1), i⟩ = false then n + 1 else lastSource n (previous w)

private def source {N} (w : W N) (v : Fin N) := ∀ u, ¬ arc w u v

private lemma src_cast {N} (w : W (N + 1)) (v : Fin N) :
    source w v.castSucc ↔ source (previous w) v := by
  constructor
  · intro h i
    exact h i.castSucc
  · intro h i
    refine Fin.lastCases ?_ (fun i ↦ h i) i
    intro e
    have a := e.choose
    change N < v.val at a
    omega

private lemma src_last {N} (w : W (N + 1)) : source w (Fin.last N) ↔ ∀ i, col w i = false := by
  constructor
  · intro h i
    apply Bool.eq_false_iff.mpr
    intro e
    exact h i.castSucc ⟨i.isLt, e⟩
  · intro h i e
    obtain ⟨lt, eq⟩ := e
    have a := h ⟨i.val, lt⟩
    unfold col at a
    rw [eq] at a
    contradiction

private lemma src_spec : ∀ n (w : W (n + 1)), (∃ v : Fin (n + 1), source w v ∧ v.val =
    lastSource n w) ∧ ∀ v, source w v → v.val ≤ lastSource n w
  | 0, w => by
    refine ⟨⟨0, fun _ e ↦ Nat.not_lt_zero _ e.choose, rfl⟩, ?_⟩
    intro v _
    have h := v.isLt
    change v.val ≤ 0
    omega
  | n + 1, w => by
    obtain ⟨⟨v, hv, eq⟩, old⟩ := src_spec n (previous w)
    rw [lastSource]
    split_ifs with h
    · exact ⟨⟨Fin.last _, (src_last w).mpr h, rfl⟩, fun u _ ↦ Nat.le_of_lt_succ u.isLt⟩
    · refine ⟨⟨v.castSucc, (src_cast w v).mpr hv, eq⟩, fun u ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i h ↦ old i ((src_cast w i).mp h)) u
      exact fun s ↦ (h ((src_last w).mp s)).elim

noncomputable section

private def law {α : Type*} [Fintype α] (p : I) := randomSubsetLaw (fun _ : α ↦ p)

private instance instIsProbabilityMeasureLaw {α : Type*} [Fintype α] (p : I) :
    IsProbabilityMeasure (law (α := α) p) := by
  unfold law
  infer_instance

private def pr {α : Type*} [Fintype α] (p : I) (A : (α → Bool) → Prop) := (law p).real {w | A w}

private def wt {α : Type*} [Fintype α] (p : I) (w : α → Bool) : ℝ :=
    ∏ i, if w i then (p : ℝ) else 1 - (p : ℝ)

private lemma atom_wt {α : Type*} [Fintype α] (p : I) (w : α → Bool) : (law p).real {w} = wt p w :=
    randomSubsetLaw_real_singleton ..

private lemma finite_sum {α : Type*} [Fintype α] (p : I) (s : Finset (α → Bool)) :
    (law p).real (s : Set (α → Bool)) = ∑ w ∈ s, wt p w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert w s hw ih =>
    rw [coe_insert, ← Set.singleton_union, measureReal_union (by simpa using
      hw) s.finite_toSet.measurableSet, sum_insert hw, ih, atom_wt]

private lemma pr_sum {α : Type*} [Fintype α] [DecidableEq α] (p : I) (A : (α → Bool) →
    Prop) [DecidablePred A] : pr p A = ∑ w, if A w then wt p w else 0 := by
  rw [← sum_filter, ← finite_sum]
  unfold pr
  congr 1
  ext
  simp

private lemma sum_wt {α : Type*} [Fintype α] [DecidableEq α] (p : I) :
    (∑ w : α → Bool, wt p w) = 1 := by
  rw [← finite_sum, coe_univ, probReal_univ]

private lemma sure {α : Type*} [Fintype α] (p : I) {A : (α → Bool) → Prop} (h : ∀ w, A w) :
    pr p A = 1 := by
  have eq : {w | A w} = Set.univ := Set.eq_univ_of_forall h
  rw [pr, eq, probReal_univ]

private lemma eq_pr {α : Type*} [Fintype α] (p : I) {A B : (α → Bool) → Prop} (h : ∀ w, A w ↔ B w) :
    pr p A = pr p B := by
  rw [show A = B from funext (fun w ↦ propext (h w))]

private lemma difference {α : Type*} [Fintype α] (p : I) {A B : (α → Bool) → Prop} (sub : ∀ w, B w →
    A w) : pr p (fun w ↦ A w ∧ ¬ B w) = pr p A - pr p B := measureReal_sdiff (μ :=
    law p) (show {w| B w} ⊆ {w| A w} from fun x ↦ sub x) (Set.toFinite _).measurableSet

private def build {N} (u : W N) (c : Fin N → Bool) (e : Edge (N + 1)) :=
    (Fin.lastCases (motive := fun j : Fin (N + 1) ↦ Fin j.val → Bool) c (fun j i ↦ u ⟨j,
    i⟩) e.1) e.2

private def splitW (N : ℕ) : W (N + 1) ≃ W N × (Fin N → Bool) := by
  refine ⟨fun w ↦ (previous w, col w), fun z ↦ build z.1 z.2, ?_, ?_⟩
  · intro w
    funext ⟨j, i⟩
    revert i
    refine Fin.lastCases ?_ (fun j ↦ ?_) j <;> intro i <;> simp [build, col, previous]
  · rintro ⟨u, c⟩
    apply Prod.ext <;> funext i
    · cases i
      simp [previous, build]
    · simp [col, build]

private lemma build_old {N} (u : W N) (c : Fin N → Bool) : previous (build u c) = u := by
  funext i
  cases i
  simp [build, previous]

private lemma build_col {N} (u : W N) (c : Fin N → Bool) : col (build u c) = c := by
  funext i
  simp [col, build]

private lemma build_wt {N} (p : I) (u : W N) (c : Fin N → Bool) :
    wt p (build u c) = wt p u * wt p c := by
  unfold wt
  rw [Fintype.prod_sigma, Fin.prod_univ_castSucc, Fintype.prod_sigma]
  simp [build]
-- Split the base Bernoulli product into the previously sampled graph and an independent column.

private lemma by_col {N} (p : I) (A : W (N + 1) → Prop) :
    pr p A = ∑ u : W N, wt p u * pr p (fun c : Fin N → Bool ↦ A (build u c)) := by
  classical
  rw [pr_sum, ←(splitW N).symm.sum_comp (fun w ↦ if A w then wt p w else 0), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [pr_sum, mul_sum]
  apply sum_congr rfl
  intro c _
  change (if A (build u c) then wt p (build u c) else 0) = _
  by_cases h : A (build u c) <;> simp [h, build_wt]

private lemma prior {N} (p : I) (A : W N → Prop) :
    pr p (fun w : W (N + 1) ↦ A (previous w)) = pr p A := by
  classical
  rw [by_col, pr_sum]
  apply sum_congr rfl
  intro u _
  simp only [build_old]
  rw [pr_sum]
  by_cases h : A u <;> simp [h, sum_wt]

private lemma failure {N} (p : I) (A : W N → Prop) (S : W N → Finset (Fin N)) {k} (sz : ∀ u, A u →
    (S u).card = k) : pr p (fun w : W (N + 1) ↦ A (previous w) ∧ ∀ i ∈ S (previous w), col w i =
    false) = pr p A * (1 - (p : ℝ)) ^ k := by
  classical
  rw [by_col, pr_sum, sum_mul]
  apply sum_congr rfl
  intro u _
  simp only [build_old, build_col]
  by_cases h : A u
  · simp only [h, true_and, ite_true]
    congr 1
    have e := randomSubsetLaw_real_avoidEvent (fun _ : Fin N ↦ p) (S u)
    simpa only [pr, law, avoidEvent, prod_const, sz u h] using e
  · simp only [h, false_and, ite_false, zero_mul]
    simp [pr]

private def Q (p : I) : ℝ := 1 - p

private def F (q : ℝ) (n d : ℕ) := ∏ i ∈ range (n - d), (1 - q ^ (d + 1 + i))

private lemma F_above {n d} (q : ℝ) (h : n ≤ d) : F q n d = 1 := by
  simp [F, Nat.sub_eq_zero_of_le h]

private lemma F_step {n d} (q : ℝ) (h : d ≤ n) : F q (n + 1) d = F q n d * (1 - q ^ (n + 1)) := by
  unfold F
  rw [show n + 1 - d = n - d + 1 by omega, prod_range_succ, show d + 1 + (n - d) = n + 1 by omega]

private lemma F_shift {n d} (q : ℝ) (h : d + 1 ≤ n) :
    F q n d = F q n (d + 1) * (1 - q ^ (d + 1)) := by
  unfold F
  rw [show n - d = (n - (d + 1)) + 1 by omega, prod_range_succ']
  simp only [Nat.add_zero]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [show d + 1 + (i + 1) = (d + 1) + 1 + i by omega]

private lemma atom_of_cdf {n} (p : I) (X : W (n + 1) → ℕ) (cdf : ∀ d, pr p (fun w ↦ X w ≤ d) =
    F (Q p) n d) {d} (hd : d ≤ n) : pr p (fun w ↦ X w = d) = (Q p) ^ d * F (Q p) n d := by
  cases d with
  | zero =>
    simpa only [pow_zero, one_mul, Nat.le_zero] using cdf 0
  | succ d =>
    rw [show pr p (fun w ↦ X w = d + 1) = pr p (fun w ↦ X w ≤ d + 1 ∧ ¬ X w ≤ d) from
      eq_pr p (fun w ↦ by omega), difference p (A := fun w ↦ X w ≤ d + 1) (B := fun w ↦ X w ≤
      d) (fun w h ↦ Nat.le_succ_of_le h), cdf, cdf, F_shift _ hd]
    ring

private lemma D_fail {n d} (p : I) :
    pr p (fun w : W (n + 2) ↦ deficit n (previous w) = d ∧ miss w) = pr p (fun w ↦ deficit n w =
    d) * (Q p) ^ (n + 1 - d) := by
  unfold Q miss
  apply failure p (fun w ↦ deficit n w = d) (reached n)
  intro w eq
  have h := (size_bounds w).2
  unfold deficit at eq
  omega
-- At the boundary d, an incoming miss moves mass out of the CDF. Its probability is
-- q^(n+1-d) times the old atom; the two powers of q combine to q^(n+1).

private lemma D_cdf (p : I) : ∀ n d, pr p (fun w ↦ deficit n w ≤ d) = F (Q p) n d
  | 0, d => by
    rw [F_above _ (Nat.zero_le _)]
    apply sure
    intro w
    exact (max_deficit w).trans (Nat.zero_le _)
  | n + 1, d => by
    by_cases hd : d ≤ n
    · rw [F_step _ hd]
      let A (w : W (n + 2)) := deficit n (previous w) ≤ d
      let B (w : W (n + 2)) := deficit n (previous w) = d ∧ miss w
      rw [eq_pr p (A := fun w ↦ deficit (n + 1) w ≤ d) (B := fun w ↦ A w ∧ ¬ B w) (fun w ↦
        by unfold A B; rw [nextD]; split_ifs <;> simp_all; omega), difference p (fun w (h : B w) ↦
        h.1.le)]
      change pr p (fun w : W (n + 2) ↦ deficit n (previous w) ≤ d) - pr p (fun w : W (n + 2) ↦
          deficit n (previous w) = d ∧ miss w) = _
      rw [prior p (fun w ↦ deficit n w ≤ d), D_cdf p n, D_fail,
        atom_of_cdf p (deficit n) (D_cdf p n) hd]
      rw [show (Q p) ^ d * F (Q p) n d * (Q p) ^ (n + 1 - d) = F (Q p) n d * (Q p) ^ (n +
        1) by rw [mul_comm ((Q p) ^ d), mul_assoc, ← pow_add, show d + (n + 1 - d) = n +
        1 by omega]]
      ring
    · rw [F_above _ (by omega : n + 1 ≤ d)]
      apply sure
      exact fun w ↦ (max_deficit w).trans (by omega)

private lemma M_cdf (p : I) : ∀ n d, pr p (fun w ↦ lastSource n w ≤ d) = F (Q p) n d
  | 0, d => by
    rw [F_above _ (Nat.zero_le _)]
    apply sure
    exact fun _ ↦ Nat.zero_le _
  | n + 1, d => by
    by_cases hd : d ≤ n
    · let A (w : W (n + 2)) := lastSource n (previous w) ≤ d
      let B (w : W (n + 2)) := A w ∧ ∀ i ∈ (univ : Finset (Fin (n + 1))), col w i = false
      have f : pr p B = pr p (fun w ↦ lastSource n w ≤ d) * (Q p) ^ (n + 1) :=
          failure (N := n + 1) p (fun w ↦ lastSource n w ≤ d) (fun _ ↦ univ) (k := n + 1) (fun _ _ ↦
          by simp)
      rw [eq_pr p (A := fun w ↦ lastSource (n + 1) w ≤ d) (B := fun w ↦ A w ∧ ¬ B w) (fun w ↦
        by unfold A B; rw [lastSource]; simp only [mem_univ, true_implies, col]; split_ifs <;>
        simp_all; omega), difference p (fun _ (h : B _) ↦ h.1), f]
      dsimp only [A]
      rw [prior p (fun w ↦ lastSource n w ≤ d), M_cdf p n, F_step _ hd]
      ring
    · rw [F_above _ (by omega : n + 1 ≤ d)]
      apply sure
      intro w
      obtain ⟨v, _, eq⟩ := (src_spec (n + 1) w).1
      have z := v.isLt
      omega

private lemma joint {n d} (p : I) (hd : d ≤ n) :
    pr p (fun w : W (n + 2) ↦ deficit n (previous w) = d ∧ miss w) = (Q p) ^ (n + 1) *
    F (Q p) n d := by
  rw [D_fail, atom_of_cdf p (deficit n) (D_cdf p n) hd, mul_comm ((Q p) ^ d), mul_assoc, ← pow_add,
    show d + (n + 1 - d) = n + 1 by omega, mul_comm]

private lemma Q_bounds (p : I) : 0 ≤ Q p ∧ Q p ≤ 1 := ⟨sub_nonneg.mpr p.2.2, sub_le_self _ p.2.1⟩

private lemma F_bounds {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1) (n d : ℕ) :
    0 ≤ F q n d ∧ F q n d ≤ 1 :=
  ⟨prod_nonneg (fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ lo hi)),
   prod_le_one₀ (fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ lo hi)) (fun _ _ ↦
       sub_le_self _ (pow_nonneg lo _))⟩

private def G (q : ℝ) (n d : ℕ) := ∑ i ∈ range (n - d), q ^ (d + 1 + i)

private lemma product_error {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1) (n d : ℕ) :
    1 - F q n d ≤ G q n d := by
  unfold F G
  generalize n - d = k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [prod_range_succ, sum_range_succ]
    have z : (∏ i ∈ range k, (1 - q ^ (d + 1 + i))) ≤ 1 :=
        prod_le_one₀ (fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ lo hi)) (fun _ _ ↦
        sub_le_self _ (pow_nonneg lo _))
    linarith only [ih, mul_le_mul_of_nonneg_right z (pow_nonneg lo (d + 1 + k))]

private lemma geom_bound {q : ℝ} (lo : 0 ≤ q) (hi : q < 1) (k : ℕ) :
    (∑ i ∈ range k, q ^ i) ≤ 1 / (1 - q) := by
  rw [le_div_iff₀ (sub_pos.mpr hi), geom_sum_mul_neg]
  linarith [pow_nonneg lo k]

private lemma tail_bound {q : ℝ} (lo : 0 ≤ q) (hi : q < 1) (n d : ℕ) :
    1 - F q n d ≤ q ^ (d + 1) / (1 - q) := by
  apply (product_error lo hi.le n d).trans
  unfold G
  simp_rw [pow_add q (d + 1), ← mul_sum]
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (geom_bound lo hi _) (pow_nonneg lo _)

private lemma aggregate {n} (p : I) (S : Finset ℕ) (sub : S ⊆ range (n + 1)) :
    pr p (fun w : W (n + 2) ↦ deficit n (previous w) ∈ S ∧ miss w)=
      (Q p) ^ (n + 1) * ∑ d ∈ S, F (Q p) n d := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [pr]
  | @insert a S ha ih =>
    have separate : Disjoint {w : W (n + 2) | deficit n (previous w) = a ∧ miss w}
        {w | deficit n (previous w) ∈ S ∧ miss w} :=
            Set.disjoint_left.mpr (fun w h g ↦ ha (h.1 ▸ g.1))
    have eq : {w : W (n + 2) | deficit n (previous w) ∈ insert a S ∧ miss w}=
        {w | deficit n (previous w) = a ∧ miss w} ∪ {w | deficit n (previous w) ∈ S ∧ miss w} := by
      ext w
      simp only [Set.mem_union, Set.mem_ofPred_eq, mem_insert]
      tauto
    rw [pr, eq, measureReal_union separate (Set.toFinite _).measurableSet, sum_insert ha, mul_add]
    change pr p (fun w : W (n + 2) ↦ deficit n (previous w) = a ∧ miss w) + pr p _ = _
    rw [joint p (Nat.le_of_lt_succ (mem_range.mp (sub (mem_insert_self ..)))),
      ih ((subset_insert ..).trans sub)]

private def totalF (q : ℝ) (n : ℕ) := ∑ d ∈ range (n + 1), F q n d

private lemma miss_prob (n : ℕ) (p : I) :
    pr p (miss (n := n)) = (Q p) ^ (n + 1) * totalF (Q p) n := by
  have h := aggregate (n := n) p (range (n + 1)) Subset.rfl
  exact (eq_pr p (A := miss) (B := fun w : W (n + 2) ↦ deficit n (previous w) ∈ range (n + 1) ∧
      miss w)
    (fun w ↦ by simp only [mem_range, Nat.lt_succ_iff, max_deficit, true_and])).trans h
-- Summing the geometric tail bounds costs only a constant, uniformly in the number of labels.

private lemma sum_loss {q : ℝ} (lo : 0 ≤ q) (hi : q < 1) {n} (S : Finset ℕ) (sub : S ⊆ range (n +
    1)) :
    0 ≤ (S.card : ℝ) - (∑ d ∈ S, F q n d) ∧ (S.card : ℝ) - (∑ d ∈ S, F q n d) ≤ q /
        (1 - q) ^ 2 := by
  have id : (S.card : ℝ) - (∑ d ∈ S, F q n d) = ∑ d ∈ S, (1 - F q n d) := by
    rw [sum_sub_distrib]
    simp
  rw [id]
  refine ⟨sum_nonneg (fun d _ ↦ sub_nonneg.mpr (F_bounds lo hi.le n d).2), ?_⟩
  apply (sum_le_sum (fun d (_ : d ∈ S) ↦ tail_bound lo hi n d)).trans
  apply (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ ↦ div_nonneg (pow_nonneg lo _)
      (sub_nonneg.mpr hi.le))).trans
  rw [← sum_div]
  simp_rw [pow_succ, ← sum_mul]
  have h := mul_le_mul_of_nonneg_right (geom_bound lo hi (n + 1)) lo
  apply (div_le_div_of_nonneg_right h (sub_nonneg.mpr hi.le)).trans_eq
  field_simp [sub_ne_zero.mpr hi.ne']

private lemma truncated_joint {n} (p : I) (k : ℕ) (hk : k ≤ n) :
    pr p (fun w : W (n + 2) ↦ deficit n (previous w) ≤ k ∧ miss w)=
      (Q p) ^ (n + 1) * ∑ d ∈ range (k + 1), F (Q p) n d := by
  simpa only [mem_range, Nat.lt_succ_iff] using aggregate (n := n) p (range (k +
      1)) (range_mono (by omega))

private lemma F_avg {q : ℝ} (lo : 0 ≤ q) (hi : q < 1) {S : ℕ → Finset ℕ} (sub : ∀ n,
    S n ⊆ range (n + 1)) :
    Tendsto (fun n : ℕ ↦ (((S n).card : ℝ) - ∑ d ∈ S n, F q n d) / (n + 1)) atTop (𝓝 0) := by
  have inf : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  apply squeeze_zero' _ _ (tendsto_const_nhds.div_atTop (a := q / (1 - q) ^ 2) inf) <;>
      apply Eventually.of_forall <;> intro n
  · exact div_nonneg (sum_loss lo hi (S n) (sub n)).1 (by positivity)
  · exact div_le_div_of_nonneg_right (sum_loss lo hi (S n) (sub n)).2 (by positivity)

private lemma total_lim {q : ℝ} (lo : 0 ≤ q) (hi : q < 1) :
    Tendsto (fun n : ℕ ↦ totalF q n / (n + 1)) atTop (𝓝 1) := by
  have z := (tendsto_const_nhds (x := (1 : ℝ))).sub (F_avg lo hi (S := fun n ↦ range (n +
      1)) (fun _ ↦ Subset.rfl))
  rw [sub_zero] at z
  apply z.congr
  intro n
  rw [card_range, Nat.cast_add, Nat.cast_one]
  unfold totalF
  field_simp
  ring

private lemma rare {p : I} (lo : 0 < Q p) (hi : Q p < 1) :
    Tendsto (fun n : ℕ ↦ pr p (miss (n := n)) / ((n + 1) * (Q p) ^ (n + 1))) atTop (𝓝 1) := by
  apply (total_lim lo.le hi).congr
  intro n
  rw [miss_prob]
  field_simp

private lemma conditioned {p : I} (lo : 0 < Q p) (hi : Q p < 1) {k : ℕ → ℕ} {x : ℝ} (le : ∀ n, k n ≤
    n)
    (h : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n + 1)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ pr p (fun w : W (n + 2) ↦ deficit n (previous w) ≤ k n ∧ miss w) /
        pr p (miss (n := n))) atTop (𝓝 x) := by
  have inf : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have count := h.add (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) inf)
  rw [add_zero] at count
  have top := count.sub (F_avg lo.le hi (S := fun n ↦ range (k n + 1)) (fun n ↦
      range_mono (Nat.succ_le_succ (le n))))
  rw [sub_zero] at top
  have z := top.div (total_lim lo.le hi) one_ne_zero
  rw [div_one] at z
  apply z.congr
  intro n
  rw [miss_prob, truncated_joint p (k n) (le n)]
  dsimp only [Pi.div_apply]
  rw [card_range, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private def A (q : ℝ) (d : ℕ) := q ^ (d + 1) / (1 - q)

private lemma decreasing {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1) {a b : ℕ} (h : a ≤ b) :
    q ^ b ≤ q ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_of_le_one_right (pow_nonneg lo _) (pow_le_one₀ lo hi)

private lemma geom_exact {q : ℝ} (lo : 0 ≤ q) (hi : q < 1) (n d : ℕ) :
    G q n d = max (A q d - A q n) 0 := by
  have pos := sub_pos.mpr hi
  by_cases h : d ≤ n
  · have le := decreasing lo hi.le (Nat.succ_le_succ h)
    unfold A
    rw [max_eq_left (sub_nonneg.mpr (div_le_div_of_nonneg_right le pos.le)), G, ← sub_div,
      eq_div_iff pos.ne']
    simp_rw [pow_add q (d + 1), ← mul_sum]
    rw [mul_assoc, geom_sum_mul_neg, mul_sub, mul_one, ← pow_add, show d + 1 + (n - d) = n +
      1 by omega]
  · have l : n ≤ d := by
      omega
    have le := decreasing lo hi.le (Nat.succ_le_succ l)
    simp only [G, Nat.sub_eq_zero_of_le l, range_zero, sum_empty]
    exact (max_eq_right (sub_nonpos.mpr (div_le_div_of_nonneg_right le pos.le))).symm
-- The logarithm is squeezed by the geometric sum and its largest single summand.

private lemma log_bounds {q : ℝ} (lo : 0 ≤ q) (hi : q < 1) (n d : ℕ) :
    -(G q n d) / (1 - q ^ (d + 1)) ≤ Real.log (F q n d) ∧ Real.log (F q n d) ≤ -(G q n d) := by
  have a : q ^ (d + 1) < 1 := pow_lt_one₀ lo hi (by omega)
  have upper (i : ℕ) := decreasing lo hi.le (show d + 1 ≤ d + 1 + i by omega)
  have pp (i : ℕ) : 0 < 1 - q ^ (d + 1 + i) := sub_pos.mpr (lt_of_le_of_lt (upper i) a)
  rw [F, Real.log_prod (fun i _ ↦ (pp i).ne')]
  unfold G
  rw [← sum_neg_distrib, sum_div]
  constructor <;> apply sum_le_sum <;> intro i _
  · have low := Real.one_sub_inv_le_log_of_pos (pp i)
    apply le_trans _ low
    rw [show 1 - (1 - q ^ (d + 1 + i))⁻¹ = -(q ^ (d + 1 + i)) / (1 - q ^ (d + 1 +
      i)) by field_simp [(pp i).ne']; ring]
    rw [div_le_div_iff₀ (sub_pos.mpr a) (pp i)]
    nlinarith only [mul_le_mul_of_nonneg_left (upper i) (pow_nonneg lo (d + 1 + i))]
  · apply (Real.log_le_sub_one_of_pos (pp i)).trans_eq
    ring

private lemma F_pos {q : ℝ} (lo : 0 ≤ q) (hi : q < 1) (n d : ℕ) : 0 < F q n d :=
  prod_pos (fun i _ ↦ sub_pos.mpr (pow_lt_one₀ lo hi (by omega)))

private lemma product_limit {q : ℕ → ℝ} {d : ℕ → ℕ} (q0 : ∀ n, 0 ≤ q n) (q1 : ∀ n, q n < 1)
    (small : Tendsto (fun n ↦ q n ^ (d n + 1)) atTop (𝓝 0)) {v : ℝ}
    (mass : Tendsto (fun n ↦ G (q n) n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n ↦ F (q n) n (d n)) atTop (𝓝 (Real.exp (-v))) := by
  have den := (tendsto_const_nhds (x := (1 : ℝ))).sub small
  rw [sub_zero] at den
  have low := mass.neg.div den one_ne_zero
  rw [div_one] at low
  have lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' low mass.neg (Eventually.of_forall (fun n ↦
      (log_bounds (q0 n) (q1 n) n (d n)).1)) (Eventually.of_forall (fun n ↦
      (log_bounds (q0 n) (q1 n) n (d n)).2))
  apply (Real.continuous_exp.continuousAt.tendsto.comp lim).congr
  intro n
  exact Real.exp_log (F_pos (q0 n) (q1 n) ..)

private def keep (l : ℝ) := Real.exp (-l)

private def center (l : ℝ) := Real.log l⁻¹

private lemma scale_lim {l : ℕ → ℝ} (pos : ∀ n, 0 < l n) (z : Tendsto l atTop (𝓝 0)) :
    Tendsto (fun n ↦ l n / (1 - keep (l n))) atTop (𝓝 1) := by
  have e : Tendsto (fun n ↦ keep (l n)) atTop (𝓝 1) := by
    simpa [keep, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp z.neg
  have mid : Tendsto (fun n ↦ (1 - keep (l n)) / l n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' e tendsto_const_nhds _ _ <;>
        apply Eventually.of_forall <;> intro n
    · rw [le_div_iff₀ (pos n)]
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (l n)) (Real.exp_pos (-l n)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      unfold keep
      linarith only [h]
    · rw [div_le_one (pos n)]
      unfold keep
      linarith only [Real.add_one_le_exp (-l n)]
  simpa only [inv_div, inv_one] using mid.inv₀ one_ne_zero

private lemma A_id {l : ℝ} (pos : 0 < l) (k : ℕ) :
    A (keep l) k = Real.exp (-(l * k - center l)) * keep l * (l / (1 - keep l)) := by
  unfold A keep center
  rw [pow_succ, ← Real.exp_nat_mul, show - (l * (k : ℝ) - Real.log l⁻¹) = k * (-l) +
    Real.log l⁻¹ by ring, Real.exp_add, Real.exp_log (inv_pos.mpr pos)]
  field_simp

private lemma A_factor {l : ℕ → ℝ} (pos : ∀ n, 0 < l n) (z : Tendsto l atTop (𝓝 0)) :
    Tendsto (fun n ↦ keep (l n) * (l n / (1 - keep (l n)))) atTop (𝓝 1) := by
  have e : Tendsto (fun n ↦ keep (l n)) atTop (𝓝 1) := by
    simpa [keep, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp z.neg
  simpa only [one_mul] using e.mul (scale_lim pos z)

private lemma A_lim {l : ℕ → ℝ} {d : ℕ → ℕ} {x : ℝ} (pos : ∀ n, 0 < l n) (z : Tendsto l atTop (𝓝 0))
    (h : Tendsto (fun n ↦ l n * d n - center (l n)) atTop (𝓝 x)) :
        Tendsto (fun n ↦ A (keep (l n)) (d n)) atTop (𝓝 (Real.exp (-x))) := by
  have y := (Real.continuous_exp.continuousAt.tendsto.comp h.neg).mul (A_factor pos z)
  rw [mul_one] at y
  apply y.congr
  intro n
  rw [A_id (pos n), mul_assoc]
  rfl

private lemma A_vanish {l : ℕ → ℝ} (pos : ∀ n, 0 < l n) (z : Tendsto l atTop (𝓝 0))
    (h : Tendsto (fun n : ℕ ↦ l n * n - center (l n)) atTop atTop) :
        Tendsto (fun n ↦ A (keep (l n)) n) atTop (𝓝 0) := by
  have y := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).mul (A_factor pos z)
  rw [zero_mul] at y
  apply y.congr
  intro n
  rw [A_id (pos n), mul_assoc]
  rfl

private lemma window {l : ℕ → ℝ} {d : ℕ → ℕ} {x b : ℝ} (pos : ∀ n,
    0 < l n) (z : Tendsto l atTop (𝓝 0))
    (h : Tendsto (fun n ↦ l n * d n - center (l n)) atTop (𝓝 x)) (endval : Tendsto (fun n ↦
        A (keep (l n)) n) atTop (𝓝 b)) :
    Tendsto (fun n ↦ F (keep (l n)) n (d n)) atTop (𝓝 (Real.exp (-max (Real.exp (-x) - b) 0))) := by
  have q0 (n) : 0 ≤ keep (l n) := (Real.exp_pos _).le
  have q1 (n) : keep (l n) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pos n))
  have a := A_lim pos z h
  have qlim : Tendsto (fun n ↦ keep (l n)) atTop (𝓝 1) := by
    simpa [keep, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp z.neg
  have sm := a.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub qlim)
  rw [sub_self, mul_zero] at sm
  apply product_limit q0 q1 _ _
  · apply sm.congr
    intro n
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (q1 n).ne')
  · apply ((a.sub endval).max (tendsto_const_nhds (x := (0 : ℝ)))).congr
    intro n
    exact (geom_exact (q0 n) (q1 n) n (d n)).symm

private def threshold (l x : ℝ) := ⌊(x + center l) / l⌋₊

private lemma threshold_limit {l : ℕ → ℝ} (pos : ∀ n, 0 < l n) (z : Tendsto l atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n ↦ l n * (threshold (l n) x : ℝ) - center (l n)) atTop (𝓝 x) := by
  have plus : Tendsto l atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨z, Eventually.of_forall pos⟩
  have c := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp plus)
  have low := (tendsto_const_nhds (x := x)).sub z
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds _ _ <;>
      filter_upwards [c.eventually_ge_atTop (-x)] with n h <;> change - x ≤ center (l n) at h
  · have b := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((x + center (l n)) / l n)) (pos n)
    rw [mul_div_cancel₀ _ (pos n).ne'] at b
    change x - l n ≤ l n * (⌊_⌋₊:ℝ) - _
    linarith
  · have b := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg (by linarith : 0 ≤ x +
        center (l n)) (pos n).le)) (pos n).le
    rw [mul_div_cancel₀ _ (pos n).ne'] at b
    change l n * (⌊_⌋₊:ℝ) - _ ≤ x
    linarith

private lemma threshold_event {l : ℕ → ℝ} (pos : ∀ n, 0 < l n) (z : Tendsto l atTop (𝓝 0)) (x : ℝ) :
    ∀ᶠ n in atTop, ∀ d : ℕ, l n * d - center (l n) ≤ x ↔ d ≤ threshold (l n) x := by
  have plus : Tendsto l atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨z, Eventually.of_forall pos⟩
  have c := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp plus)
  filter_upwards [c.eventually_ge_atTop (-x)] with n h d
  change - x ≤ center (l n) at h
  rw [threshold, Nat.le_floor_iff (div_nonneg (by linarith : 0 ≤ x + center (l n)) (pos n).le),
    le_div_iff₀ (pos n)]
  constructor <;> intro b <;> linarith

/-- **Bernoulli graph probability.** Every possible forward arc is present independently
with probability $p$; the vertex order is fixed before sampling the graph.

Source: the independent-edge model of Frieze–Karoński
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=21). -/
public def probability {N : ℕ} (p : I) (A : (Edge N → Bool) → Prop) :=
  (randomSubsetLaw (fun _ : Edge N ↦ p)).real {w | A w}

/-- **The last source is attained and is maximal.** Sources have no incoming directed
edge; in particular they need not be isolated in the undirected graph.

Source: derived here from the increasing orientation. -/
public theorem lastSource_spec (n : ℕ) (w : Edge (n + 1) → Bool) :
    (∃ v : Fin (n + 1), (∀ u, ¬ arc w u v) ∧ v.val = lastSource n w) ∧
    ∀ v : Fin (n + 1), (∀ u, ¬ arc w u v) → v.val ≤ lastSource n w := src_spec n w

/-- **Common finite distribution.** On labels $0,\ldots,n$, the root deficit and the
largest source label have the same CDF. The product runs over labels $d+1$ through
$n$; it is empty when $d\ge n$. Equality is in distribution, not graph by graph.

Source: derived here for the binomial graph of
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=21). -/
public theorem finite_law (n d : ℕ) (p : I) :
    let f := ∏ i ∈ range (n - d), (1 - (1 - (p : ℝ)) ^ (d + 1 + i))
    probability p (fun w ↦ deficit n w ≤ d) = f ∧
    probability p (fun w ↦ lastSource n w ≤ d) = f := ⟨D_cdf p n d, M_cdf p n d⟩

/-- **Equality of the two laws.** The number of unreachable labels and the maximum source
label induce the same probability measure on the naturals, not the same function on graphs.

Source: derived here from the common finite law. -/
public theorem same_law (n : ℕ) (p : I) :
    let μ := randomSubsetLaw (fun _ : Edge (n + 1) ↦ p)
    μ.map (deficit n) = μ.map (lastSource n) := by
  apply Measure.ext_of_singleton
  intro d
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton d),
    Measure.map_apply (measurable_of_finite _) (measurableSet_singleton d)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change pr p (fun w ↦ deficit n w = d) = pr p (fun w ↦ lastSource n w = d)
  by_cases h : d ≤ n
  · rw [atom_of_cdf p (deficit n) (D_cdf p n) h, atom_of_cdf p (lastSource n) (M_cdf p n) h]
  · apply eq_pr
    intro w
    obtain ⟨v, _, eq⟩ := (src_spec n w).1
    have hv := v.isLt
    have hd := max_deficit w
    omega

/-- **Finite mass at an exact deficit.** A factor $q^d$ times the common CDF gives
its atom, with $q=1-p$. This includes the all-reached and root-only endpoints.

Source: derived here from the column exposure law. -/
public theorem deficit_atom {n d : ℕ} (hd : d ≤ n) (p : I) :
    probability p (fun w ↦ deficit n w = d) =
      (1 - (p : ℝ)) ^ d * probability p (fun w ↦ deficit n w ≤ d) := by
  change pr p _ = (Q p) ^ d * pr p _
  rw [D_cdf p n d]
  exact atom_of_cdf p (deficit n) (D_cdf p n) hd

/-- **The next vertex is missed.** There are $n+1$ previous labels and the newly
exposed vertex is labeled $n+1$. This event is defined using paths, not sampled
as an additional independent coin.

Source: derived here for sequential exposure. -/
@[expose] public def missed (n : ℕ) (w : Edge (n + 2) → Bool) : Prop :=
  Fin.last (n + 1) ∉ reached (n + 1) w

/-- **Last-column transition and joint atom.** Given any old graph, precisely the
arcs from its reached set must be absent to miss the next vertex. At old deficit
$d$ this contributes $q^{n+1-d}$, or $q^{n+1}$ times the old deficit CDF after
multiplying by the old atom.

Source: derived here by splitting the base product law at its final column. -/
public theorem last_column {n d : ℕ} (hd : d ≤ n) (p : I) :
    let j := probability p (fun w ↦ deficit n (previous w) = d ∧ missed n w)
    j = probability p (fun w ↦ deficit n w = d) * (1 - (p : ℝ)) ^ (n + 1 - d) ∧
    j = (1 - (p : ℝ)) ^ (n + 1) * probability p (fun w ↦ deficit n w ≤ d) := by
  have eq : (fun w ↦ deficit n (previous w) = d ∧ missed n w) =
      (fun w ↦ deficit n (previous w) = d ∧ miss w) := by
    funext w
    exact propext (and_congr_right (fun _ ↦ (miss_iff w).symm))
  dsimp only
  rw [eq]
  exact ⟨D_fail p, by change pr p _ = (Q p) ^ (n + 1) * pr p _; rw [D_cdf p n d]; exact joint p hd⟩

/-- **Uniform bound on the unconditioned tail.** For fixed positive edge density the
root deficit is tight, uniformly in the number of labels.

Source: derived here by bounding the finite product. -/
public theorem tight (n d : ℕ) {p : I} (hp : 0 < (p : ℝ)) :
    probability p (fun w ↦ d < deficit n w) ≤ (1 - (p : ℝ)) ^ (d + 1) / p := by
  have hi : Q p < 1 := by
    unfold Q
    linarith
  have eq : {w : W (n + 1) | d < deficit n w} = {w | deficit n w ≤ d}ᶜ := by
    ext
    simp
  change (law p).real _ ≤ _
  rw [eq, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
  change 1 - pr p _ ≤ _
  rw [D_cdf p n d]
  simpa only [Q, sub_sub_cancel] using
    tail_bound (Q_bounds p).1 hi n d

private lemma miss_eq (n : ℕ) (p : I) : probability p (missed n) = pr p (miss (n := n)) :=
  eq_pr p (fun w ↦ (miss_iff w).symm)

/-- **Rare miss equivalent.** For fixed $0<p<1$, with $N=n+1$ old labels, the chance
of missing label $N$ is asymptotic to $N(1-p)^N$.

Source: derived here by summing the joint atom. -/
public theorem next_miss_asymptotic {p : I} (hp : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ probability p (missed n) / ((n + 1) * (1 - (p : ℝ)) ^ (n + 1)))
      atTop (𝓝 1) := by
  simpa only [miss_eq, Q] using rare (p := p) (sub_pos.mpr h1) (by unfold Q; linarith)

private lemma miss_pos (n : ℕ) {p : I} (h : (p : ℝ) < 1) : 0 < probability p (missed n) := by
  rw [miss_eq, miss_prob]
  apply mul_pos (pow_pos (sub_pos.mpr h) _)
  apply sum_pos'
  · exact fun _ _ ↦ (F_bounds (Q_bounds p).1 (Q_bounds p).2 ..).1
  · exact ⟨n, mem_range.mpr (Nat.lt_succ_self n), by rw [F_above _ le_rfl]; norm_num⟩

/-- **Conditional uniform limit after a miss.** Despite unconditioned tightness, the
old deficit divided by the old label count is asymptotically uniform on $[0,1]$
conditional on the next vertex being unreachable. The denominator is positive.

Source: derived here from the joint atom and the uniform tail bound. -/
public theorem conditional_uniform {p : I} (hp : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) (x : I) :
    (∀ n, 0 < probability p (missed n)) ∧
    Tendsto (fun n : ℕ ↦ probability p (fun w ↦
      (deficit n (previous w) : ℝ) / (n + 1) ≤ x ∧ missed n w) / probability p (missed n))
      atTop (𝓝 (x : ℝ)) := by
  refine ⟨fun n ↦ miss_pos n h1, ?_⟩
  let k (n : ℕ) := min n ⌊(x : ℝ) * (n + 1)⌋₊
  have nonneg (n : ℕ) : 0 ≤ (x : ℝ) * (n + 1) := mul_nonneg x.2.1 (by positivity)
  have inf : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have lower := (tendsto_const_nhds (x := (x : ℝ))).sub (tendsto_const_nhds.div_atTop (a :=
      (1 : ℝ)) inf)
  rw [sub_zero] at lower
  have lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n + 1)) atTop (𝓝 (x : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds _ _ <;>
        apply Eventually.of_forall <;> intro n
    · change (x : ℝ) - 1 / (n + 1 : ℝ) ≤ _
      dsimp only [k]
      rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), Nat.cast_min,
        le_min_iff]
      exact ⟨by nlinarith only [mul_le_mul_of_nonneg_right x.2.2 (show 0 ≤ (n +
          1 : ℝ) by positivity)], by linarith only [Nat.lt_floor_add_one ((x : ℝ) * (n + 1 : ℝ))]⟩
    · dsimp only [k]
      rw [div_le_iff₀ (by positivity), Nat.cast_min]
      exact (min_le_right ..).trans (Nat.floor_le (nonneg n))
  apply (conditioned (p := p) (sub_pos.mpr h1) (by unfold Q; linarith) (k := k) (fun n ↦
      min_le_left ..) lim).congr
  intro n
  rw [miss_eq]
  congr 1
  apply eq_pr
  intro w
  rw [miss_iff]
  apply and_congr_left
  intro _
  dsimp only [k]
  rw [div_le_iff₀ (by positivity), le_min_iff, Nat.le_floor_iff (nonneg n)]
  simp only [max_deficit, true_and]

/-- **Sparse-edge parameterization.** At positive intensity $\lambda$, an edge is absent
with probability $e^{-\lambda}$. Zero intensity gives the empty graph.

Source: parameterization of the
[binomial model](https://www.math.cmu.edu/~af1p/Book.pdf#page=21). -/
public def edgeDensity (l : ℝ) : I := ⟨1 - Real.exp (-max l 0), by
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _)))
  · exact sub_le_self _ (Real.exp_pos _).le⟩

private lemma scaled {l : ℕ → ℝ} (pos : ∀ n, 0 < l n) (z : Tendsto l atTop (𝓝 0))
    (x b : ℝ) (endval : Tendsto (fun n ↦ A (keep (l n)) n) atTop (𝓝 b)) :
    Tendsto (fun n ↦ probability (edgeDensity (l n)) (fun w ↦
      l n * (deficit n w : ℝ) - center (l n) ≤ x)) atTop
      (𝓝 (Real.exp (-max (Real.exp (-x) - b) 0))) := by
  apply (window pos z (threshold_limit pos z x) endval).congr'
  filter_upwards [threshold_event pos z x] with n h
  have eq := eq_pr (edgeDensity (l n)) (fun w : W (n + 1) ↦ h (deficit n w))
  rw [D_cdf] at eq
  change _ = pr _ _
  rw [eq]
  simp [Q, edgeDensity, keep, max_eq_left (pos n).le]

/-- **Full Gumbel window.** As the edge intensity tends to zero, the centered scaled
deficit has the standard Gumbel CDF when the last label is beyond the window.

Source: derived here by estimating the logarithm of the common finite product. -/
public theorem gumbel_window {l : ℕ → ℝ} (pos : ∀ n, 0 < l n) (z : Tendsto l atTop (𝓝 0))
    (far : Tendsto (fun n : ℕ ↦ l n * n - Real.log (l n)⁻¹) atTop atTop) (x : ℝ) :
    Tendsto (fun n ↦ probability (edgeDensity (l n)) (fun w ↦
      l n * (deficit n w : ℝ) - Real.log (l n)⁻¹ ≤ x)) atTop (𝓝 (gumbelCDF 0 1 x)) := by
  simpa only [center, sub_zero, max_eq_left (Real.exp_pos _).le, gumbelCDF, div_one] using
    scaled pos z x 0 (A_vanish pos z far)

/-- **Finite-boundary Gumbel window.** If the scaled last label has finite limit $c$,
the limit is the standard Gumbel law conditioned to be at most $c$. Thus the CDF is
one for $x\ge c$, with the endpoint included.

Source: derived here; the upper boundary comes from the finite ordered graph. -/
public theorem truncated_window {l : ℕ → ℝ} {c : ℝ} (pos : ∀ n, 0 < l n)
    (z : Tendsto l atTop (𝓝 0))
    (last : Tendsto (fun n : ℕ ↦ l n * n - Real.log (l n)⁻¹) atTop (𝓝 c))
    (x : ℝ) : Tendsto (fun n ↦ probability (edgeDensity (l n)) (fun w ↦
      l n * (deficit n w : ℝ) - Real.log (l n)⁻¹ ≤ x)) atTop
      (𝓝 (gumbelCDF 0 1 (min x c) / gumbelCDF 0 1 c)) := by
  have h := scaled pos z x (Real.exp (-c)) (A_lim pos z (d := id) last)
  have eq : gumbelCDF 0 1 (min x c) / gumbelCDF 0 1 c =
      Real.exp (-max (Real.exp (-x) - Real.exp (-c)) 0) := by
    unfold gumbelCDF
    simp only [sub_zero, div_one, ← Real.exp_sub]
    rcases le_total x c with le | le
    · rw [min_eq_left le, max_eq_left (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg le)))]
      congr 1
      ring
    · rw [min_eq_right le, max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg le)))]
      simp
  rw [eq]
  exact h

end

end MathlibExt.Probability.OrderedRandomGraphRootDeficit
