/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RandomSubset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The root cluster in a percolated recursive tree

At each arrival the new label chooses a uniformly random older parent. Independently,
retain its parent edge with probability $p$. We count the vertices still reachable
from label zero in this **finite growing tree**, not survival on an infinite regular tree.
The index $n$ counts arrivals; the vertex count is $N=n+1$.

If the old root component has $s$ vertices, a uniform parent falls in it with probability
$s/N$. The new vertex joins it only if its edge is retained. This gives a scalar transition
and diagonalizes the recursion on rising factorials: the multiplier of the order-$k$
moment is $1+kp/N$. The transition is proved from reachability before it is used in the
probability calculations. A history's weight uses C17's independent `randomSubsetLaw`
for the retention mask and the uniform mass $1/n!$ for the parent choices.

In the window $(1-p)\log N\to c$, with one retention probability for each row, the root
fraction converges in mean square to $e^{-c}$. Its variance times $\log N$ tends to
$ce^{-2c}$. For the smaller variance scale one must retain the cancellation between the
first two moments. We expand the logarithms of their exact products at $p=1$: the linear
term in the log ratio telescopes, while the sum of the quadratic errors is uniformly
bounded by a constant times $(1-p)^2$. No distributional fluctuation limit is claimed.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*,
[§20.2, printed pp. 452–453](https://www.math.cmu.edu/~af1p/Book.pdf#page=463), for the
recursive-tree model only. The percolation moments, window and variance constant are derived here.
-/

noncomputable section
open Finset Filter Topology SimpleGraph unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset
namespace MathlibExt.Probability.Percolation.RecursiveTreeRootCluster

/-- **Parent and retention history.** At index $i$ the arriving label $i+1$ chooses one of
$i+1$ older vertices; the accompanying bit says whether that edge is retained. There are
$n+1$ vertices after $n$ arrivals, with the original root at label zero.

Source: Frieze–Karoński [§20.2, p. 453](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
for the recursive tree; the retention marks are added here. -/
public abbrev History (n : ℕ) := (i : Fin n) → Fin (i.val + 1) × Bool

/-- **Append a marked parent choice.** Keep every earlier entry; the last entry
names the new vertex's parent and the state of its parent edge.

Source: the marked construction is derived here from Frieze–Karoński,
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
@[expose] public def appendEdge {n} (h : History n) (u : Fin (n + 1)) (b : Bool) :
    History (n + 1) :=
    Fin.snoc (α := fun i ↦ Fin (i.val + 1) × Bool) h (u, b)

private def extEquiv (n : ℕ) : History n × (Fin (n + 1) × Bool) ≃ History (n + 1) :=
    (Equiv.prodComm ..).trans (Fin.snocEquiv (fun i ↦ Fin (i.val + 1) × Bool))

private def add {n} (G : SimpleGraph (Fin n)) (u : Fin n) (b : Bool) : SimpleGraph (Fin (n + 1)) :=
    G.map Fin.castSuccEmb ⊔ SimpleGraph.fromRel (fun i j ↦ b = true ∧ i = Fin.last n ∧ j =
    u.castSucc)

private lemma old_old {n} (G : SimpleGraph (Fin n)) (u : Fin n) (b : Bool) (i j : Fin n) :
    (add G u b).Adj i.castSucc j.castSucc ↔ G.Adj i j := by
  change (G.map Fin.castSuccEmb).Adj (Fin.castSuccEmb i) (Fin.castSuccEmb j) ∨ _ ↔ _
  rw [SimpleGraph.map_adj_apply]
  simp [SimpleGraph.fromRel_adj, Fin.castSucc_ne_last]

private lemma last_old {n} (G : SimpleGraph (Fin n)) (u : Fin n) (b : Bool) (j : Fin n) :
    (add G u b).Adj (Fin.last n) j.castSucc ↔ b = true ∧ j = u := by
  change (G.map Fin.castSuccEmb).Adj _ _ ∨ _ ↔ _
  rw [SimpleGraph.map_adj]
  simp [SimpleGraph.fromRel_adj, Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last j)]

-- Project the new vertex back to its parent. A retained new edge projects to
-- equality, and old edges project to genuine edges.
private lemma drop_edge {n} (G : SimpleGraph (Fin n)) (u : Fin n) (b : Bool) (i j : Fin (n +
    1)) (e : (add G u b).Adj i j) :
    let f : Fin (n + 1) → Fin n := Fin.lastCases u id
    G.Reachable (f i) (f j) := by
  intro f
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      exact .refl _
    | cast j =>
      obtain ⟨_, rfl⟩ := (last_old ..).mp e
      simp [f]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨_, rfl⟩ := (last_old ..).mp e.symm
      simp [f]
    | cast j =>
      simpa [f] using ((old_old ..).mp e).reachable

private lemma drop_walk {n} (G : SimpleGraph (Fin n)) (u : Fin n) (b : Bool) {i j}
    (p : (add G u b).Walk i j) :
    let f : Fin (n + 1) → Fin n := Fin.lastCases u id
    G.Reachable (f i) (f j) := by
  induction p with
  | nil =>
    exact .refl _
  | cons e _ ih =>
    exact (drop_edge G u b _ _ e).trans ih

private lemma old_reach {n} (G : SimpleGraph (Fin n)) (u : Fin n) (b : Bool) (i j : Fin n) :
    (add G u b).Reachable i.castSucc j.castSucc ↔ G.Reachable i j := by
  constructor
  · rintro ⟨w⟩
    simpa using drop_walk G u b w
  · intro p
    let f : G →g add G u b := ⟨Fin.castSucc, fun {i j} e ↦ (old_old ..).mpr e⟩
    exact p.map f

private lemma stuck {V} {G : SimpleGraph V} {i j} (p : G.Walk i j) (no : ∀ t, ¬ G.Adj i t) :
    i = j := by
  cases p with
  | nil =>
    rfl
  | cons e _ =>
    exact (no _ e).elim

private lemma last_reach {n} (G : SimpleGraph (Fin n)) (u : Fin n) (b : Bool) (i : Fin n) :
    (add G u b).Reachable i.castSucc (Fin.last n) ↔ b = true ∧ G.Reachable i u := by
  constructor
  · intro p
    obtain ⟨w⟩ := p
    refine ⟨?_, by simpa using drop_walk G u b w⟩
    by_contra hb
    have no (j) : ¬(add G u b).Adj (Fin.last n) j := by
      induction j using Fin.lastCases with
      | last =>
        simp
      | cast j =>
        simp [last_old, hb]
    exact (Ne.symm (Fin.castSucc_ne_last i)) (stuck w.reverse no)
  · rintro ⟨hb, p⟩
    exact ((old_reach ..).mpr p).trans ((last_old G u b u).mpr ⟨hb, rfl⟩).symm.reachable

/-- **Retained graph.** Insert the new vertex and its single edge to the chosen parent
when the mark is true. When the mark is false the new vertex remains isolated at birth.

Source: derived here for the model in Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public def graph : {n : ℕ} → History n → SimpleGraph (Fin (n + 1))
  | 0, _ =>
    ⊥
  | n + 1, h =>
    add (graph (Fin.init h)) (h (Fin.last n)).1 (h (Fin.last n)).2

private lemma graph_ext {n} (h : History n) (u : Fin (n + 1)) (b : Bool) :
    graph (appendEdge h u b) = add (graph h) u b := by
  simp [graph, appendEdge, Fin.init_snoc, Fin.snoc_last]

/-- **Size of the actual root component.** Count all vertices reachable from zero in
the retained graph, including the root itself.

Source: derived here for the
[§20.2 recursive tree](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
of Frieze–Karoński. -/
public def size {n} (h : History n) : ℕ := by
  classical
  exact (univ.filter fun v ↦ (graph h).Reachable 0 v).card

open scoped Classical in
private lemma size_step {n} (h : History n) (u : Fin (n + 1)) (b : Bool) :
    size (appendEdge h u b) = size h + (if b = true ∧ (graph h).Reachable 0 u then 1 else 0) := by
  classical
  unfold size
  rw [card_filter, Fin.sum_univ_castSucc]
  simp_rw [graph_ext]
  have e : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  rw [e]
  simp_rw [old_reach, last_reach]
  rw [← card_filter]

private def bit (p : I) (b : Bool) : ℝ := if b then p.val else 1 - p.val

/-- **Probability of a marked history.** The recursive parent table is uniform and
independent of all edge marks. The marks have `RandomSubset.randomSubsetLaw` with the
same retention probability at each arrival.

Source: Frieze–Karoński [§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) for the tree
model; independent edge retention is added here. -/
public def weight {n} (p : I) (h : History n) : ℝ :=
    (randomSubsetLaw (fun _ : Fin n ↦ p)).real {fun i ↦ (h i).2} / n.factorial

private lemma wt {n} (p : I) (h : History n) : weight p h = (∏ i, bit p (h i).2) / n.factorial := by
  rw [weight, randomSubsetLaw_real_singleton]
  rfl

private lemma wt_step {n} (p : I) (h : History n) (u : Fin (n + 1)) (b : Bool) :
    weight p (appendEdge h u b) = weight p h * bit p b / (n + 1 : ℝ) := by
  rw [wt, Fin.prod_univ_castSucc, wt, Nat.factorial_succ, Nat.cast_mul]
  simp [appendEdge, Fin.snoc_last, Fin.snoc_castSucc, div_eq_mul_inv, mul_inv_rev]
  ring

/-- **Expectation over all parent tables and retention masks.** There are $n+1$ vertices
at index $n$; histories are weighted rather than counted equally unless $p=1/2$.

Source: derived here for Frieze–Karoński's
[§20.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
@[expose] public def mean {n} (p : I) (F : History n → ℝ) := ∑ h, weight p h * F h

private def next {n} (p : I) (h : History n) (F : History (n + 1) → ℝ) :=
    (∑ u : Fin (n + 1), ∑ b : Bool, bit p b * F (appendEdge h u b)) / (n + 1 : ℝ)

private lemma tower {n} (p : I) (F : History (n + 1) → ℝ) :
    mean p F = mean p (fun h ↦ next p h F) := by
  unfold mean next
  rw [← Equiv.sum_comp (extEquiv n)]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro u _
  rw [Finset.mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro b _
  change weight p (appendEdge h u b) * F (appendEdge h u b) = _
  rw [wt_step]
  ring

-- Sum first over the new mark, then count the eligible parents in the old history.
private lemma next_change {n} (p : I) (h : History n) (F : ℕ → ℝ) :
    next p h (fun t ↦ F (size t)) = F (size h) + (p.val * size h / (n + 1 : ℝ)) * (F (size h +
    1) - F (size h)) := by
  classical
  have row (u : Fin (n + 1)) : (∑ b : Bool, bit p b * F (size (appendEdge h u b))) = F (size h) +
      (if (graph h).Reachable 0 u then p.val * (F (size h + 1) - F (size h)) else 0) := by
    rw [Fintype.sum_bool]
    simp_rw [size_step]
    by_cases hit : (graph h).Reachable 0 u <;> simp [hit, bit] <;> ring
  unfold next
  simp_rw [row]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter,
    sum_const, nsmul_eq_mul]
  change ((n + 1 : ℕ) * F (size h) + (size h : ℝ) * _) / (n + 1 : ℝ) = _
  push_cast
  field_simp

private def P (n : ℕ) (t : ℝ) := ∏ j ∈ range n, (1 + t / (j + 1 : ℝ))

private lemma positive (n) {t : ℝ} (ht : 0 ≤ t) : 0 < P n t := prod_pos (fun i _ ↦ by positivity)

private lemma zero_size (h : History 0) : size h = 1 := by
  classical
  unfold size
  have eq (x : Fin 1) : (graph h).Reachable 0 x := by
    rw [Subsingleton.elim x 0]
  simp [eq]

private lemma mean_const_mul {n} (p : I) (F : History n → ℝ) (a : ℝ) :
    mean p (fun h ↦ F h * a) = mean p F * a := by
  unfold mean
  rw [sum_mul]
  apply sum_congr rfl
  intro _ _
  ring

private lemma moment {n} (p : I) (k : ℕ) :
    mean p (fun h : History n ↦ ((size h).ascFactorial k : ℝ)) = k.factorial * P n (k * p.val) := by
  induction n with
  | zero =>
    simp [mean, zero_size, wt, P, Nat.one_ascFactorial]
  | succ n ih =>
    rw [tower]
    have row (h : History n) : next p h (fun t ↦ ((size t).ascFactorial k : ℝ)) =
        ((size h).ascFactorial k : ℝ) * (1 + k * p.val / (n + 1 : ℝ)) := by
      rw [next_change p h (fun s ↦ (s.ascFactorial k : ℝ))]
      have a : (size h : ℝ) * ((size h + 1).ascFactorial k : ℝ) = (size h + k : ℝ) *
          ((size h).ascFactorial k : ℝ) := by
        exact_mod_cast Nat.succ_ascFactorial (size h) k
      field_simp
      linear_combination p.val * a
    simp_rw [row]
    rw [mean_const_mul, ih]
    simp [P, prod_range_succ, mul_assoc]

/-- **Every rising-factorial moment of the root size.** At $N=n+1$ vertices, its
order-$k$ moment is $k!\prod_{j=1}^{N-1}(1+kp/j)$. This includes order zero and
both extreme retention probabilities, without a conditioning denominator.

Source: derived here for the recursive-tree model of Frieze–Karoński,
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem rising_moments (n k : ℕ) (p : I) :
    mean p (fun h : History n ↦ ((size h).ascFactorial k : ℝ)) =
      k.factorial * ∏ j ∈ range n, (1 + k * p.val / (j + 1 : ℝ)) := moment p k

private lemma normalized (n : ℕ) (p : I) : mean p (fun _ : History n ↦ (1 : ℝ)) = 1 := by
  simpa [P] using (moment (n := n) p 0)

private lemma first (n : ℕ) (p : I) : mean p (fun h : History n ↦ (size h : ℝ)) = P n p := by
  simpa [Nat.ascFactorial_succ] using (moment (n := n) p 1)

private lemma second (n : ℕ) (p : I) :
    mean p (fun h : History n ↦ (size h : ℝ) ^ 2) = 2 * P n (2 * p.val) - P n p := by
  have h := moment (n := n) p 2
  rw [← first n p, eq_sub_iff_add_eq]
  unfold mean at *
  norm_num only [Nat.factorial, Nat.cast_ofNat] at h
  rw [← sum_add_distrib]
  convert h using 1
  norm_num
  apply sum_congr rfl
  intro x _
  simp [Nat.ascFactorial_succ]
  ring

/-- **Root fraction.** The denominator is the full number of vertices, including
the initial root, whether or not any edges are retained.

Source: derived here for Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
@[expose] public def fraction {n : ℕ} (h : History n) := (size h : ℝ) / (n + 1 : ℝ)

/-- **Variance of the root fraction.** This averages over both the recursive tree
and its independent edge marks at the same retention probability.

Source: derived here for Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public def variance (n : ℕ) (p : I) :=
    mean p (fun h : History n ↦ (fraction h - mean p (fraction (n := n))) ^ 2)

private def M (n : ℕ) (p : I) := P n p / (n + 1 : ℝ)

private def R (n : ℕ) (p : I) := 2 * P n (2 * p.val) / (P n p) ^ 2

private lemma average (n) (p : I) : mean p (fraction (n := n)) = M n p := by
  change mean p (fun h : History n ↦ (size h : ℝ) / (n + 1 : ℝ)) = P n p / (n + 1 : ℝ)
  simp only [div_eq_mul_inv, mean_const_mul, first]

private lemma mse (n : ℕ) (p : I) (a : ℝ) :
    mean p (fun h : History n ↦ (fraction h - a) ^ 2) = (2 * P n (2 * p.val) - P n p) / (n +
    1 : ℝ) ^ 2 - 2 * a * M n p + a ^ 2 := by
  have z : a ^ 2 = mean p (fun _ : History n ↦ (1 : ℝ)) * a ^ 2 := by
    rw [normalized, one_mul]
  rw [← second, ← average]
  rw [z]
  unfold mean fraction
  rw [sum_div, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro _ _
  field_simp
  ring

private lemma variance_id (n : ℕ) (p : I) :
    variance n p = M n p ^ 2 * (R n p - 1) - M n p / (n + 1 : ℝ) := by
  rw [variance, mse, average]
  unfold R M
  have h := (positive n p.property.1).ne'
  field_simp
  ring

private lemma mse_var (n : ℕ) (p : I) (a : ℝ) :
    mean p (fun h : History n ↦ (fraction h - a) ^ 2) = variance n p + (M n p - a) ^ 2 := by
  rw [variance, mse, mse, average]
  ring

private def eps (p : I) := 1 - p.val

private lemma eps_nonneg (p : I) : 0 ≤ eps p := sub_nonneg.mpr p.property.2

private lemma eps_le (p : I) : eps p ≤ 1 := by
  unfold eps
  linarith [p.property.1]

private def Q (n : ℕ) (d a : ℝ) := ∏ j ∈ range n, (1 - d / (j + a : ℝ))

-- Divide the first two rising moments by their fully retained counterparts.
private lemma M_prod (n) (p : I) : M n p = Q n (eps p) 2 := by
  induction n with
  | zero =>
    simp [M, P, Q]
  | succ n ih =>
    unfold M P Q at *
    rw [prod_range_succ, prod_range_succ, ← ih]
    push_cast
    unfold eps
    field_simp
    ring

private lemma second_prod (n) (p : I) :
    2 * P n (2 * p.val) / ((n + 1 : ℝ) * (n + 2 : ℝ)) = Q n (2 * eps p) 3 := by
  induction n with
  | zero =>
    norm_num [P, Q]
  | succ n ih =>
    unfold P Q at *
    rw [prod_range_succ, prod_range_succ, ← ih]
    push_cast
    unfold eps
    field_simp
    ring

private lemma R_prod (n) (p : I) : R n p = ((n + 2 : ℝ) / (n + 1 : ℝ)) * (Q n (2 * eps p) 3 /
    (Q n (eps p) 2) ^ 2) := by
  rw [← M_prod, ← second_prod]
  unfold R M
  field_simp [positive n p.property.1 |>.ne']

private def H (n : ℕ) (a : ℝ) := ∑ j ∈ range n, (j + a : ℝ)⁻¹

private lemma h2 (n : ℕ) : H n 2 = (harmonic (n + 1) : ℝ) - 1 := by
  induction n with
  | zero =>
    norm_num [H, harmonic_succ, harmonic_zero]
  | succ n ih =>
    rw [H, sum_range_succ, ← H, ih, harmonic_succ (n + 1)]
    push_cast
    ring

private lemma diffH (n : ℕ) : H n 2 - H n 3 = 1 / 2 - (n + 2 : ℝ)⁻¹ := by
  induction n with
  | zero =>
    norm_num [H]
  | succ n ih =>
    unfold H at *
    rw [sum_range_succ, sum_range_succ]
    push_cast
    linear_combination ih

private lemma invSquares (n : ℕ) {a : ℝ} (ha : 2 ≤ a) :
    (∑ j ∈ range n, ((j + a : ℝ)⁻¹) ^ 2) ≤ 1 - (n + 1 : ℝ)⁻¹ := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have J : (0 : ℝ) < n + 1 := by
      positivity
    have den : (0 : ℝ) < n + a := by
      linarith
    have t : ((n + a : ℝ)⁻¹) ^ 2 ≤ 1 / ((n + 1 : ℝ) * (n + 2)) := by
      rw [inv_pow, one_div, inv_le_inv₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ a - 2 by linarith) (show 0 ≤ (n : ℝ) + a + (n +
          2) by linarith)]
    have eq : (1 : ℝ) / ((n + 1) * (n + 2)) = (n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹ := by
      field_simp
      ring
    rw [eq] at t
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    linarith

-- The shifts are at least two. Summing the squared reciprocals gives a uniform
-- Taylor error, independent of the number of factors in the row.
private lemma logQ (n : ℕ) {a d : ℝ} (ha : 2 ≤ a) (hd : 0 ≤ d) (d1 : d ≤ 1) :
    0 < Q n d a ∧ |Real.log (Q n d a) + d * H n a| ≤ 2 * d ^ 2 := by
  have frac (j : ℕ) : 0 ≤ d / (j + a) ∧ d / (j + a) ≤ 1 / 2 := by
    have h : 0 < (j : ℝ) + a := by
      have := Nat.cast_nonneg (α := ℝ) j
      linarith
    exact ⟨div_nonneg hd h.le, (div_le_iff₀ h).mpr (by
      have := Nat.cast_nonneg (α := ℝ) j
      linarith)⟩
  have pos (j : ℕ) : 0 < 1 - d / (j + a) := by
    linarith [(frac j).2]
  refine ⟨prod_pos (fun j _ ↦ pos j), ?_⟩
  rw [Q, Real.log_prod (fun j _ ↦ (pos j).ne'), H, Finset.mul_sum, ← sum_add_distrib]
  have term (j : ℕ) : |Real.log (1 - d / (j + a)) + d * (j + a)⁻¹| ≤ 2 * d ^ 2 * ((j +
      a)⁻¹) ^ 2 := by
    let u := d / (j + a)
    obtain ⟨lo, hi⟩ := frac j
    change 0 ≤ u at lo
    change u ≤ 1 / 2 at hi
    have b := Real.abs_log_sub_add_sum_range_le (x := u) (by rw [abs_of_nonneg lo]; linarith) 1
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one,
      abs_of_nonneg lo] at b
    rw [← div_eq_mul_inv]
    change |Real.log (1 - u) + u| ≤ _
    rw [add_comm]
    apply b.trans
    have e : 0 < 1 - u := by
      linarith
    apply (div_le_iff₀ e).mpr
    have f : u ^ 2 ≤ 2 * u ^ 2 * (1 - u) := by
      nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1 - 2 * u by linarith)]
    simpa [u, div_eq_mul_inv, mul_pow, mul_assoc] using f
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun j _ ↦ term j)).trans
  rw [← mul_sum]
  apply mul_le_of_le_one_right (by positivity)
  apply (invSquares n ha).trans
  have h : 0 < (n + 1 : ℝ)⁻¹ := by
    positivity
  linarith

-- This is the log of the second-moment ratio after its value at p = 1 is divided out.
private def D (n : ℕ) (p : I) := Real.log (Q n (2 * eps p) 3) - 2 * Real.log (Q n (eps p) 2)

private lemma correction (n : ℕ) (p : I) (small : eps p ≤ 1 / 2) :
    |D n p - eps p * (1 - 2 / (n + 2 : ℝ))| ≤ 12 * eps p ^ 2 := by
  have a := (logQ n (a := 2) (d := eps p) (by norm_num) (eps_nonneg p) (eps_le p)).2
  have b := (logQ n (a := 3) (d := 2 * eps p) (by norm_num) (by have := eps_nonneg p; positivity)
      (by linarith)).2
  rw [abs_le] at a b ⊢
  have h := congrArg (fun x : ℝ ↦ 2 * eps p * x) (diffH n)
  unfold D
  rw [div_eq_mul_inv (2 : ℝ)]
  constructor <;> nlinarith only [a.1, a.2, b.1, b.2, h]

private lemma ratio_exp (n : ℕ) (p : I) (small : eps p ≤ 1 / 2) :
    R n p = (1 + (n + 1 : ℝ)⁻¹) * Real.exp (D n p) := by
  have a := (logQ n (a := 2) (d := eps p) (by norm_num) (eps_nonneg p) (eps_le p)).1
  have b := (logQ n (a := 3) (d := 2 * eps p) (by norm_num) (by have := eps_nonneg p; positivity)
      (by linarith)).1
  rw [R_prod, D, Real.exp_sub, show (2 : ℝ) * Real.log _ = (2 : ℕ) *
    Real.log (Q n (eps p) 2) by norm_num, Real.exp_nat_mul, Real.exp_log a, Real.exp_log b]
  congr 1
  field_simp
  ring

private def L (n : ℕ) := Real.log (n + 1 : ℝ)

private lemma nTop : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private lemma Ltop : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp nTop

private lemma invN : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp nTop

private lemma LnN : Tendsto (fun n : ℕ ↦ L n / (n + 1 : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp nTop

private lemma eps_zero (p : ℕ → I) {c : ℝ} (window : Tendsto (fun n ↦ eps (p n) *
    L n) atTop (𝓝 c)) : Tendsto (fun n ↦ eps (p n)) atTop (𝓝 0) := by
  have h := window.div_atTop Ltop
  apply h.congr'
  filter_upwards [Ltop.eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_right₀ _ hn.ne'

private lemma mean_limit (p : ℕ → I) {c : ℝ} (window : Tendsto (fun n ↦ eps (p n) *
    L n) atTop (𝓝 c)) : Tendsto (fun n ↦ M n (p n)) atTop (𝓝 (Real.exp (-c))) := by
  have ez := eps_zero p window
  have hH : Tendsto (fun n ↦ H n 2 - L n) atTop (𝓝 (Real.eulerMascheroniConstant - 1)) := by
    have h := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    have z := h.sub_const 1
    apply z.congr'
    filter_upwards with n
    rw [h2, L]
    change (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) - 1 = _
    push_cast
    ring
  have main : Tendsto (fun n ↦ eps (p n) * H n 2) atTop (𝓝 c) := by
    have z := window.add (ez.mul hH)
    norm_num at z
    apply z.congr'
    filter_upwards with n
    ring
  have rem : Tendsto (fun n ↦ Real.log (M n (p n)) + eps (p n) * H n 2) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have sq : Tendsto (fun n ↦ 2 * eps (p n) ^ 2) atTop (𝓝 0) := by
      simpa using (ez.pow 2).const_mul 2
    apply squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) sq
    rw [M_prod]
    exact (logQ n (by norm_num) (eps_nonneg _) (eps_le _)).2
  have z := rem.sub main
  rw [zero_sub] at z
  have loglim : Tendsto (fun n ↦ Real.log (M n (p n))) atTop (𝓝 (-c)) := by
    simpa only [add_sub_cancel_right] using z
  apply ((Real.continuous_exp.tendsto _).comp loglim).congr'
  filter_upwards with n
  apply Real.exp_log
  unfold M
  exact div_pos (positive _ (p n).property.1) (by positivity)

private lemma L_nonneg (n : ℕ) : 0 ≤ L n :=
    Real.log_nonneg (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)

-- Restore the first-order term before converting from the logarithm to the ratio.
private lemma ratio_limit (p : ℕ → I) {c : ℝ} (window : Tendsto (fun n ↦ eps (p n) *
    L n) atTop (𝓝 c)) : Tendsto (fun n ↦ (R n (p n) - 1) * L n) atTop (𝓝 c) := by
  have ez := eps_zero p window
  have small : ∀ᶠ n in atTop, eps (p n) ≤ 1 / 2 :=
      (ez.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono (fun _ h ↦ h.le)
  have inv2 : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  let d (n : ℕ) := D n (p n)
  let t (n : ℕ) := eps (p n) * (1 - 2 / (n + 2 : ℝ))
  have coeff := (tendsto_const_nhds (x := (1 : ℝ))).sub (inv2.const_mul 2)
  norm_num at coeff
  have leading : Tendsto (fun n ↦ t n * L n) atTop (𝓝 c) := by
    have h := window.mul coeff
    rw [mul_one] at h
    apply h.congr'
    filter_upwards with n
    unfold t
    ring
  have diff : Tendsto (fun n ↦ (d n - t n) * L n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (window.mul ez).const_mul 12
    norm_num at h
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ h
    filter_upwards [small] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (L_nonneg n)]
    calc
      |d n - t n| * L n ≤ (12 * eps (p n) ^ 2) * L n :=
          mul_le_mul_of_nonneg_right (correction _ _ hn) (L_nonneg n)
      _ = _ := by
        ring
  have dl : Tendsto (fun n ↦ d n * L n) atTop (𝓝 c) := by
    have h := diff.add leading
    rw [zero_add] at h
    apply h.congr'
    filter_upwards with n
    ring
  have dz : Tendsto d atTop (𝓝 0) := by
    apply (dl.div_atTop Ltop).congr'
    filter_upwards [Ltop.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_right₀ _ hn.ne'
  have expd : Tendsto (fun n ↦ Real.exp (d n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp dz
  have quadratic : Tendsto (fun n ↦ (Real.exp (d n) - 1 - d n) * L n) atTop (𝓝 0) := by
    have h := dl.mul dz
    rw [mul_zero] at h
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ h
    filter_upwards [(dz.abs.eventually_lt_const (by norm_num : |(0 : ℝ)|<1))] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (L_nonneg n)]
    apply (mul_le_mul_of_nonneg_right (Real.abs_exp_sub_one_sub_id_le hn.le) (L_nonneg n)).trans_eq
    ring
  have e := ((quadratic.add dl).add (LnN.mul expd))
  norm_num at e
  apply e.congr'
  filter_upwards [small] with n hn
  rw [ratio_exp _ _ hn]
  dsimp only [d]
  ring

private lemma variance_limit (p : ℕ → I) {c : ℝ} (window : Tendsto (fun n ↦ eps (p n) *
    L n) atTop (𝓝 c)) : Tendsto (fun n ↦ variance n (p n) * L n) atTop (𝓝 (c * Real.exp (-(2 *
    c)))) := by
  have m := mean_limit p window
  have v := ((m.pow 2).mul (ratio_limit p window)).sub (m.mul LnN)
  rw [mul_zero, sub_zero, mul_comm (Real.exp (-c) ^ 2), ← Real.exp_nat_mul, show (2 : ℕ) *
    (-c : ℝ) = -(2 * c) by push_cast; ring] at v
  apply v.congr'
  filter_upwards with n
  rw [variance_id]
  ring

/-- **Mean-square root-cluster window.** If $(1-p_n)\log N\to c$ at $N=n+1$ vertices,
the fraction connected to the original root tends in mean square to $e^{-c}$. Each
row uses a common $p_n$ for all its edges; this is not a different retention parameter
for each successive arrival within one tree.

Source: the window is derived here. Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463) supplies the recursive-tree model only. -/
public theorem root_window (p : ℕ → I) {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.log (n + 1 : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ mean (p n) (fun t : History n ↦ (fraction t - Real.exp (-c)) ^ 2))
      atTop (𝓝 0) := by
  have v := (variance_limit p h).div_atTop Ltop
  have z : Tendsto (fun n ↦ variance n (p n)) atTop (𝓝 0) := by
    apply v.congr'
    filter_upwards [Ltop.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_right₀ _ hn.ne'
  have m := ((mean_limit p h).sub_const (Real.exp (-c))).pow 2
  norm_num at m
  have e := z.add m
  norm_num at e
  apply e.congr'
  filter_upwards with n
  exact (mse_var ..).symm

/-- **Logarithmic variance scale of the root fraction.** Write $N=n+1$ and use the same
retention $p_n$ for every edge of the tree in row $n$. If $(1-p_n)\log N\to c$, then
$\log N$ times the variance of the root fraction tends to $ce^{-2c}$. This limit is
positive for $c>0$ and zero for $c=0$; no nonzero scale or fluctuation law is asserted
when $c=0$.

Source: derived here for the recursive-tree model of Frieze–Karoński,
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem variance_window (p : ℕ → I) {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.log (n + 1 : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ Real.log (n + 1 : ℝ) * variance n (p n))
      atTop (𝓝 (c * Real.exp (-(2 * c)))) := by
  apply (variance_limit p h).congr'
  exact Eventually.of_forall (fun _ ↦ mul_comm ..)

/-- **Root membership from the parent table.** The initial label is in the root component.
An arriving vertex is in that component if the edge is open and its parent belongs.

Source: derived here for Frieze–Karoński's
[§20.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
@[expose] public def member : {n : ℕ} → History n → Fin (n + 1) → Bool
  | 0, _, _ =>
    true
  | n + 1, h, i =>
    Fin.lastCases ((h (Fin.last n)).2 && member (Fin.init h) (h (Fin.last n)).1)
      (member (Fin.init h)) i

/-- **The ancestor test is actual graph reachability.** The new vertex has only its
single retained edge to an older vertex, so it cannot connect two old components.

Source: derived here for the recursive-tree model of Frieze–Karoński,
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem reachable_iff_member {n} (h : History n) (i : Fin (n + 1)) :
    (graph h).Reachable 0 i ↔ member h i = true := by
  induction n with
  | zero =>
    have eq : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    subst i
    simp [member]
  | succ n ih =>
    change (add (graph (Fin.init h)) _ _).Reachable (0 : Fin (n + 1)).castSucc i ↔ _
    induction i using Fin.lastCases with
    | last =>
      rw [last_reach, ih]
      simp [member]
    | cast i =>
      rw [old_reach, ih]
      simp [member]

/-- **Computable component census.** Filter the vertices by the ancestor test to
obtain the cardinality of the root component for any marked parent table.

Source: derived here for Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem size_eq_count {n} (h : History n) :
    size h = (univ.filter fun i ↦ member h i = true).card := by
  classical
  unfold size
  congr 1
  apply Finset.ext
  intro i
  simp [reachable_iff_member]

/-- **One-step law after a fixed marked history.** At $N=n+1$ vertices let $s$ be the old
root-component size. Average over a fresh uniform parent and an independent edge mark of
retention probability $p$. Any observable of the next size then uses masses $ps/N$ at
$s+1$ and $1-ps/N$ at $s$. This transition is defined even after a zero-weight history; it
is not a quotient conditioning on an event of probability zero.

Source: derived here for Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem transition {n} (p : I) (h : History n) (F : ℕ → ℝ) :
    (∑ u : Fin (n + 1), ((1 - p.val) * F (size (appendEdge h u false)) +
      p.val * F (size (appendEdge h u true)))) / (n + 1 : ℝ) =
        F (size h) + (p.val * size h / (n + 1 : ℝ)) * (F (size h + 1) - F (size h)) := by
  rw [← next_change]
  unfold next
  congr 1
  apply sum_congr rfl
  intro u _
  rw [Fintype.sum_bool]
  simp [bit, appendEdge]
  ring

/-- **Exact mean of the fraction.** The loss at each arrival multiplies the normalized
mean by $1-(1-p)/(j+2)$, starting with fraction one at zero arrivals.

Source: derived here for Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem fraction_mean (n : ℕ) (p : I) :
    mean p (fraction (n := n)) = ∏ j ∈ range n, (1 - (1 - p.val) / (j + 2 : ℝ)) :=
    (average n p).trans (M_prod n p)

/-- **Variance from the first two rising moments.** With $N=n+1$, $A=E[C_N]$,
$B=E[C_N(C_N+1)]$, the variance of the fraction is $(B-A-A^2)/N^2$.

Source: derived here for Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem variance_exact (n : ℕ) (p : I) :
    let a := ∏ j ∈ range n, (1 + p.val / (j + 1 : ℝ))
    let b := 2 * ∏ j ∈ range n, (1 + 2 * p.val / (j + 1 : ℝ))
    variance n p = (b - a - a ^ 2) / (n + 1 : ℝ) ^ 2 := by
      change variance n p = (2 * P n (2 * p.val) - P n p - P n p ^ 2) / _
      rw [variance, mse, average]
      unfold M
      field_simp
      ring

/-- **The history weights form a probability law.** This includes the masks of
zero probability at $p=0$ or $1$.

Source: derived here from the [§20.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=463)
of Frieze–Karoński and independent Bernoulli retention. -/
public theorem history_law (n : ℕ) (p : I) :
    (∀ h : History n, 0 ≤ weight p h) ∧ (∑ h : History n, weight p h) = 1 := by
  refine ⟨fun h ↦ ?_, by simpa [mean] using normalized n p⟩
  rw [wt]
  apply div_nonneg _ (by positivity)
  apply prod_nonneg
  intro i _
  cases z : (h i).2 <;> simp [bit, p.property.1, sub_nonneg.mpr p.property.2]

/-- **At half retention all marked histories are equiprobable.** Each of the $n!$
parent tables and $2^n$ retention patterns describes a distinct outcome.

Source: derived here for Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem half_weight {n} (h : History n) :
    weight (⟨1 / 2, by constructor <;> norm_num⟩ : I) h = 1 / (n.factorial * (2 : ℝ) ^ n) := by
  rw [wt]
  have c (b : Bool) : bit (⟨1 / 2, by constructor <;> norm_num⟩ : I) b = 1 / 2 := by
    cases b <;> norm_num [bit]
  simp_rw [c]
  simp [div_eq_mul_inv, mul_inv_rev]

/-- **The parent/mark sample space.** Each of the $n!$ increasing parent tables
can be paired with any of the $2^n$ edge-retention masks.

Source: parent model from Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463); marked count derived here. -/
public theorem history_card (n : ℕ) : Fintype.card (History n) = n.factorial * 2 ^ n := by
  induction n with
  | zero =>
    simp [History]
  | succ n ih =>
    rw [← Fintype.card_congr (extEquiv n), Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, ih, Nat.factorial_succ, pow_succ]
    ring

/-- **Appending one parent edge.** Old reachability from zero does not change. The
new last label is reachable precisely when its mark is open and its parent was
reachable in the old graph. This also applies when the parent is itself the root.

Source: derived here for Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem append_reachability {n} (h : History n) (u : Fin (n + 1)) (b : Bool) :
    let h' := appendEdge h u b
    (∀ i : Fin (n + 1), (graph h').Reachable 0 i.castSucc ↔ (graph h).Reachable 0 i) ∧
      ((graph h').Reachable 0 (Fin.last (n + 1)) ↔ b = true ∧ (graph h).Reachable 0 u) := by
  change (∀ i : Fin (n + 1), (graph (appendEdge h u b)).Reachable (0 : Fin (n +
      1)).castSucc i.castSucc ↔ _) ∧ ((graph (appendEdge h u b)).Reachable (0 : Fin (n +
      1)).castSucc _ ↔ _)
  rw [graph_ext]
  exact ⟨fun _ ↦ old_reach .., last_reach ..⟩

/-- **Probability of gaining one root vertex after a fixed history.** Of $N=n+1$ possible
parents, $s$ belong to the old root component. A fresh uniform parent and an independent
edge mark give growth probability $ps/N$. This averages over the next choice, even if
the fixed old history has zero probability at $p=0$ or $p=1$.

Source: derived here for the recursive tree of Frieze–Karoński,
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem join_probability {n} (p : I) (h : History n) :
    let grows := fun (u : Fin (n + 1)) (b : Bool) ↦ size (appendEdge h u b) = size h + 1
    (∑ u : Fin (n + 1), ((1 - p.val) * (if grows u false then 1 else 0) +
      p.val * (if grows u true then 1 else 0))) / (n + 1 : ℝ) = p.val * size h / (n + 1 : ℝ) := by
  simpa only [show size h ≠ size h + 1 by omega, ite_false, ite_true, sub_zero, mul_one,
      zero_add] using transition p h (fun s ↦ if s = size h + 1 then (1 : ℝ) else 0)

/-- **Mean root fraction in the window.** With $N=n+1$ vertices and a common retention
probability $p_n$ for all edges of row $n$, suppose $(1-p_n)\log N\to c$. Then the
mean fraction of vertices reachable from the root tends to $e^{-c}$.

Source: derived here for Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem mean_window (p : ℕ → I) {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.log (n + 1 : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ mean (p n) (fraction (n := n))) atTop (𝓝 (Real.exp (-c))) := by
  simp only [average]
  exact mean_limit p h

end MathlibExt.Probability.Percolation.RecursiveTreeRootCluster
