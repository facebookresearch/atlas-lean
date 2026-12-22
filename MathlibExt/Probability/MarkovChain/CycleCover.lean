/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime
public import MathlibExt.Probability.Statistics.WaldInequalities
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Cover time and the last vertex of a cycle walk

Start a simple random walk at any vertex of the cycle with $N\ge3$ vertices. The first
time it has visited every vertex has mean $N(N-1)/2$. The last newly visited vertex is
uniform on the $N-1$ vertices other than the start. The statements use the same path
measure and do not assert that the two random variables are independent.

Cutting at a missing vertex orders the remaining vertices as a path. Until coverage
the visited set is a single arc, so there is exactly one clockwise transition from an
unvisited to a visited vertex. Integrating this finite-time identity reduces the
mean to ordinary hitting times of a vertex and an adjacent pair. For the last vertex,
cut at the candidate: reaching both ends of the remaining path before the candidate
is necessary and sufficient. Both calculations use the first-entry boundary equations.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains
and Mixing Times*, 2nd ed., §11.1, Example 11.1, p. 150 (after Lovász, 1993),
Exercise 6.10, p. 86, and §2.1, Proposition 2.1, pp. 21–22. The finite-time tail
formula and the hitting-time summation proof of the mean are derived here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open MathlibExt.Probability.MarkovChainPath (shiftPath)
open scoped ENNReal Fin.NatCast
namespace MathlibExt.Probability.CycleCover

variable {n : ℕ}
local notation "V" => Fin (n + 3)
local notation "Ω" => ℕ → Fin (n + 3)

/-- **Fair nearest-neighbor cycle walk.** On $N=n+3$ labeled vertices, add or subtract
one modulo $N$ with equal probabilities. There is no holding step.

Source: Levin and Peres, with contributions by Wilmer, *Markov Chains and Mixing Times*,
2nd ed.,
[§11.1, Example 11.1, p. 150](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=166). -/
@[expose] public def chain (n : ℕ) : StochasticMatrix (n + 2) where
  prob x y := (if x + 1 = y then 1 / 2 else 0) + (if x - 1 = y then 1 / 2 else 0)
  nonneg := by intro x y; split_ifs <;> norm_num
  row_sum := by intro x; simp [sum_add_distrib]; norm_num

/-- **Cycle walk from a specified vertex.** Use the canonical Markov path measure
for the nearest-neighbor kernel and a Dirac starting law.

Source: LPW, [§11.1, Example 11.1](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=166). -/
public abbrev law (x : V) := markovChainMeasure (finiteChainKernel (chain n)) (Measure.dirac x)
private abbrev hit (A : Set V) := hittingAfter (fun t (w : Ω) ↦ w t) A 0
private def d (a x : V) := (x - a).val
private lemma d_lt (a x : V) : d a x < n + 3 := (x - a).isLt
private lemma dz (a x : V) : d a x = 0 ↔ x = a := by unfold d; rw [Fin.val_eq_zero_iff, sub_eq_zero]
private lemma dr (a x : V) : d a (x + 1) = if d a x = n + 2 then 0 else d a x + 1 := by
  unfold d; rw [show x + 1 - a = (x - a) + 1 by abel, Fin.val_add_one]
  split_ifs with h h' h' <;> simp_all [Fin.ext_iff]
private lemma dl (a x : V) (h : x ≠ a) : d a (x - 1) = d a x - 1 := by
  unfold d; rw [show x - 1 - a = (x - a) - 1 by abel,
    Fin.val_sub_one_of_ne_zero (sub_ne_zero.mpr h)]
private lemma shift_d (a x : V) : d (a - 1) x = d a (x + 1) := by unfold d; congr 1; abel
private lemma d1 (a x : V) : d a x = 1 ↔ x = a + 1 := by
  have eq : ((1 : V) : ℕ) = 1 := by simp
  change (x - a).val = 1 ↔ _; rw [← eq, ← Fin.ext_iff]; constructor
  · intro h; rw [← sub_add_cancel x a, h]; exact add_comm _ _
  · rintro rfl; abel

private lemma average (f : V → ℝ) (x : V) : ∑ y, (chain n).prob x y * f y =
    (f (x + 1) + f (x - 1)) / 2 := by
  simp [chain, add_mul, ite_mul, sum_add_distrib]; ring
private lemma right_pos (t : ℕ) (x : V) : 0 < (chain n).matPow t x (x + (t : V)) := by
  induction t generalizing x with
  | zero => simp [StochasticMatrix.matPow]
  | succ t ih =>
    change 0 < ∑ j, (chain n).prob x j * (chain n).matPow t j (x + ((t + 1 : ℕ) : V))
    apply lt_of_lt_of_le _ (single_le_sum (f := fun j ↦ (chain n).prob x j * _)
      (fun j _ ↦ mul_nonneg ((chain n).nonneg ..) (StochasticMatrix.matPow_nonneg ..))
      (mem_univ (x + 1)))
    apply mul_pos
    · simp [chain]; split_ifs <;> norm_num
    · convert ih (x + 1) using 2; push_cast; abel
private lemma visits (a x : V) : ∀ᵐ w ∂law x, hit {a} w < ⊤ := by
  apply ae_hittingAfter_lt_top; intro i _
  let t := (a - i).val
  have eq : i + (t : V) = a := by dsimp [t]; rw [Fin.cast_val_eq_self]; abel
  have h := right_pos t i; rw [eq, ← measureReal_eval_eq_matPow] at h
  apply lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp h).1; apply measure_mono; intro w hw
  exact (hittingAfter_coord_lt_top_iff ..).mpr ⟨t, hw⟩
private lemma enters {a x : V} {A : Set V} (ha : a ∈ A) : ∀ᵐ w ∂law x, hit A w < ⊤ := by
  filter_upwards [visits a x] with w h; obtain ⟨t, ht⟩ := (hittingAfter_coord_lt_top_iff ..).mp h
  exact (hittingAfter_coord_lt_top_iff ..).mpr ⟨t, by change w t = a at ht; simpa [ht] using ha⟩

private def legal (w : Ω) := ∀ t, w (t + 1) = w t + 1 ∨ w (t + 1) = w t - 1
private lemma ae_legal (x : V) : ∀ᵐ w ∂law x, legal w := by
  let Bad (t : ℕ) := {w : Ω | ¬ (w (t + 1) = w t + 1 ∨ w (t + 1) = w t - 1)}
  have bm (t) : MeasurableSet (Bad t) := by dsimp [Bad]; measurability
  have zero (t : ℕ) (x : V) : (law x).real (Bad t) = 0 := by
    induction t generalizing x with
    | zero =>
      let S := univ.filter fun y : V ↦ y ≠ x + 1 ∧ y ≠ x - 1
      have null (y : V) (hy : y ∈ S) : law x {w | w 1 = y} = 0 := by
        apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
        rw [measureReal_def, measureReal_eval_one]
        obtain ⟨a, b⟩ := (mem_filter.mp hy).2; simp [chain, a.symm, b.symm]
      rw [measureReal_def, measure_congr_of_eval_zero (chain n) x (E := Bad 0)
        (F := ⋃ y ∈ S, {w | w 1 = y}) (by
        intro w hw; simp [Bad, S, hw])]
      have zs : (law x) (⋃ y ∈ S, {w | w 1 = y}) = 0 :=
        (measure_biUnion_null_iff S.countable_toSet).mpr null
      exact congrArg ENNReal.toReal zs
    | succ t ih =>
      have eq : Bad (t + 1) = shiftPath 1 ⁻¹' Bad t := by ext w; simp [Bad, shiftPath, Nat.add_comm]
      rw [measureReal_def, eq, measureReal_preimage_shiftPath_one (chain n) x (bm t)]
      change ∑ y, _ * (law y).real (Bad t) = 0; simp [ih]
  apply ae_all_iff.mpr; intro t
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp (zero t x))

private def pot (a x : V) : ℝ := (d a x : ℝ) * (n + 3 - (d a x : ℝ))
private def twoPot (a x : V) : ℝ := ((d a x - 1 : ℕ) : ℝ) * (n + 3 - (d a x : ℝ))
private def frac (a x : V) : ℝ := if x = a then 1 else ((d a x : ℝ) - 1) / (n + 2)
private def pairSet (a : V) : Set V := {a, a + 1}

private lemma boundary (a x : V) (off : x ∉ pairSet a) : 2 ≤ d a x := by
  have ne : x ≠ a ∧ x ≠ a + 1 := by simpa [pairSet] using off
  have := mt (dz a x).mp ne.1; have := mt (d1 a x).mp ne.2; omega

private lemma mean_one (a x : V) : (∫⁻ w, ENat.toENNReal (hit {a} w) ∂law x).toReal = pot a x := by
  have eq := (lintegral_hittingAfter_unique (chain n) {a} (visits a)).2.2.2 (pot a)
  apply Eq.symm; apply congrFun (eq ?_ ?_) x
  · intro y out; rw [average]; have ne : y ≠ a := out; have k := d_lt a y
    have k0 : 1 ≤ d a y := by have := mt (dz ..).mp ne; omega
    simp only [pot, dr, dl _ _ ne, Nat.cast_sub k0, Nat.cast_one]
    split_ifs with eq
    · rw [eq]; push_cast; ring
    · push_cast; ring
  · rintro _ rfl; simp [pot, d]

private lemma mean_two (a x : V) :
    (∫⁻ w, ENat.toENNReal (hit (pairSet a) w) ∂law x).toReal = twoPot a x := by
  have eq := (lintegral_hittingAfter_unique (chain n) (pairSet a)
    (fun _ ↦ enters (a := a) (by simp [pairSet]))).2.2.2 (twoPot a)
  apply Eq.symm; apply congrFun (eq ?_ ?_) x
  · intro y out; rw [average]; have ne : y ≠ a := fun e ↦ out (by simp [pairSet, e])
    have k0 := boundary a y out
    simp only [twoPot, dr, dl _ _ ne]; split_ifs with eq
    · rw [eq]; simp; ring
    · rw [Nat.cast_sub (by omega : 1 ≤ d a y), Nat.cast_sub (by omega : 1 ≤ d a y - 1),
        Nat.cast_sub (by omega : 1 ≤ d a y)]; simp; ring
  · intro y hy; rcases hy with e | e
    · subst y; simp [twoPot, d]
    · change y = a + 1 at e; subst y; simp [twoPot, (d1 ..).mpr rfl]

private def first (A : Set V) (a : V) := {w : Ω | ∃ k : ℕ, hit A w = k ∧ w k = a}
private lemma first_meas (A : Set V) (a : V) : MeasurableSet (first A a) := by
  have eq : first A a = ⋃ k : ℕ, {w : Ω | w k ∈ A} ∩
      (⋂ j : ℕ, ⋂ (_ : j < k), {w : Ω | w j ∉ A}) ∩ {w : Ω | w k = a} := by
    ext w; simp [first, hittingAfter_coord_eq_coe_iff, and_assoc]
  rw [eq]; measurability
private lemma first_left (a x : V) : (law x).real (first (pairSet a) a) = frac a x := by
  have eq := (measure_hittingAfter_mem_unique (chain n) (pairSet a) {a} (by simp [pairSet])
    (fun _ ↦ enters (a := a) (by simp [pairSet]))).2.2 (frac a)
  apply Eq.symm; apply congrFun (eq ?_ ?_) x
  · intro y out; rw [average]; have ne : y ≠ a := fun e ↦ out (by simp [pairSet, e])
    have k0 := boundary a y out
    have lm : y - 1 ≠ a := by
      intro e; apply out; right; change y = a + 1; rw [← e]; abel
    simp only [frac, ite_eq_right ne, ite_eq_right lm, dl _ _ ne,
      Nat.cast_sub (by omega : 1 ≤ d a y), Nat.cast_one, dr]
    by_cases last : d a y = n + 2
    · have atA : y + 1 = a := (dz ..).mp (by simp [dr, last])
      rw [ite_eq_left atA, last]; push_cast; field_simp; ring
    · have notA : y + 1 ≠ a := mt (dz ..).mpr (by simp [dr, last])
      rw [ite_eq_right notA, ite_eq_right last]; push_cast; ring
  · intro y hy; rcases hy with e | e
    · subst y; simp [frac]
    · change y = a + 1 at e; subst y
      have ne : a + 1 ≠ a := mt (dz ..).mpr (by rw [(d1 ..).mpr rfl]; decide)
      simp [frac, ne, (d1 ..).mpr rfl, Set.indicator]

/-- **Gambler's ruin on the cut cycle.** Let $d$ be the clockwise distance from $a$ to
$x$ on the $N$-cycle. The expected time to hit $a$ is $d(N-d)$, and the expected time
to hit $\{a,a+1\}$ is $(d-1)_+(N-d)$. The probability that this pair is first hit
at $a$ is $1$ from $a$ and $(d-1)/(N-1)$ elsewhere. Hitting at time zero counts.

Source: derived for the cycle by solving the boundary equations of LPW,
[§2.1, Proposition 2.1, pp. 21–22](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=37). -/
public theorem cut_cycle (a x : V) :
    let H (A : Set V) := hittingAfter (fun k (w : Ω) ↦ w k) A 0
    let d := (x - a).val
    (∫⁻ w, ENat.toENNReal (H {a} w) ∂law x).toReal = (d : ℝ) * (n + 3 - d) ∧
    (∫⁻ w, ENat.toENNReal (H {a, a + 1} w) ∂law x).toReal = ((d - 1 : ℕ) : ℝ) * (n + 3 - d) ∧
    (law x).real {w | ∃ k : ℕ, H {a, a + 1} w = k ∧ w k = a} =
      if x = a then 1 else ((d : ℝ) - 1) / (n + 2) := by
  exact ⟨mean_one a x, mean_two a x, first_left a x⟩

private def seen (w : Ω) (t : ℕ) := (range (t + 1)).image w
private lemma mem_seen (w : Ω) (t : ℕ) (z : V) : z ∈ seen w t ↔ ∃ j ≤ t, w j = z := by
  simp [seen, mem_image]
private lemma dinj (a : V) : Function.Injective (d a) := by
  intro x y h; exact sub_left_inj.mp (Fin.ext h)
private lemma close {w : Ω} (ok : legal w) {a : V} {t : ℕ} (ha : a ∉ seen w t) {j : ℕ}
    (hj : j < t) :
    d a (w (j + 1)) ≤ d a (w j) + 1 ∧ d a (w j) ≤ d a (w (j + 1)) + 1 := by
  have miss (k) (hk : k ≤ t) : w k ≠ a := fun e ↦ ha ((mem_seen ..).mpr ⟨k, hk, e⟩)
  rcases ok j with h | h
  · rw [h, dr]; split_ifs with last
    · have : d a (w (j + 1)) = 0 := by rw [h, dr, ite_eq_left last]
      exact (miss _ (by omega) ((dz ..).mp this)).elim
    · omega
  · rw [h, dl _ _ (miss j (by omega))]; omega

-- Cut at an unvisited vertex. A second missed height cannot separate two visited
-- heights: consecutive lifted coordinates differ by one and do not wrap at the cut.
private lemma between {w : Ω} (ok : legal w) {a : V} {t : ℕ} (ha : a ∉ seen w t)
    {l r : V} (hl : l ∈ seen w t) (hr : r ∈ seen w t) {z : V}
    (lo : d a l ≤ d a z) (hi : d a z ≤ d a r) : z ∈ seen w t := by
  by_contra hz
  have diff (j) (hj : j ≤ t) : d a (w j) ≠ d a z := fun h ↦ hz ((mem_seen ..).mpr ⟨j, hj, dinj a h⟩)
  have same (j) (hj : j ≤ t) : d a (w j) < d a z ↔ d a (w 0) < d a z := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := close ok ha (show j < t by omega); have k := ih (by omega)
      have := diff j (by omega); have := diff (j + 1) hj; omega
  obtain ⟨u, hu, rfl⟩ := (mem_seen ..).mp hl; obtain ⟨v, hv, rfl⟩ := (mem_seen ..).mp hr
  have := same u hu; have := same v hv; have := diff u hu; omega

private def edgeStart (w : Ω) (t : ℕ) := univ.filter fun z : V ↦ z ∉ seen w t ∧ z + 1 ∈ seen w t
private lemma arc_count {w : Ω} (ok : legal w) (t : ℕ) :
    (edgeStart w t).card = if seen w t = univ then 0 else 1 := by
  classical
  by_cases full : seen w t = univ
  · simp [edgeStart, full]
  simp only [ite_eq_right full]
  obtain ⟨a, ha⟩ : ∃ a : V, a ∉ seen w t := by
    simpa [eq_univ_iff_forall] using full
  let S := seen w t
  have non : S.Nonempty := ⟨_, (mem_seen ..).mpr ⟨0, Nat.zero_le _, rfl⟩⟩
  obtain ⟨v, hv, mn⟩ := exists_min_image S (d a) non
  have ne : v ≠ a := fun h ↦ ha (h ▸ hv)
  have pred : v - 1 ∉ S := by
    intro mem; have u := mn _ mem; rw [dl _ _ ne] at u; have := mt (dz ..).mp ne; omega
  have back : v - 1 + 1 = v := sub_add_cancel ..
  apply card_eq_one.mpr; refine ⟨v - 1, ?_⟩; ext z
  simp only [edgeStart, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨miss, yes⟩; have := mn _ yes
    have neq : z + 1 ≠ a := fun h ↦ ha (h ▸ yes)
    have mid : d a (z + 1) = d a z + 1 := by
      rw [dr]; split_ifs with u
      · exact ((mt (dz a (z + 1)).mp neq) (by rw [dr, ite_eq_left u])).elim
      · rfl
    have hlow : d a z < d a v := by by_contra! ge; exact miss (between ok ha hv yes ge (by omega))
    have eq : z + 1 = v := dinj a (by omega); rw [← eq]; abel
  · rintro rfl; exact ⟨pred, by rw [back]; exact hv⟩

/-- **Cycle cover time.** The first time by which every vertex has been visited,
including time zero; take the maximum of the individual first hitting times, with
infinity if some vertex is never visited.

Source: LPW, [§11.1, p. 150](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=166). -/
@[expose] public def cover (w : Ω) : WithTop ℕ :=
  univ.sup fun a : V ↦ hittingAfter (fun k (v : Ω) ↦ v k) {a} 0 w
private lemma cover_tail (w : Ω) (t : ℕ) : (t : WithTop ℕ) < cover w ↔ seen w t ≠ univ := by
  rw [← not_le]; apply not_congr; change (univ.sup _ ≤ _) ↔ _
  rw [Finset.sup_le_iff, eq_univ_iff_forall]
  have h (z : V) : hit {z} w ≤ (t : WithTop ℕ) ↔ z ∈ seen w t := by
    rw [← not_lt, lt_hittingAfter_coord_iff]; simp [mem_seen]
  simpa only [mem_univ, true_implies] using forall_congr' h
private lemma measurable_tail (t : ℕ) : MeasurableSet {w : Ω | (t : WithTop ℕ) < cover w} := by
  have eq : {w : Ω | (t : WithTop ℕ) < cover w} =
      ⋃ a : V, {w : Ω | (t : WithTop ℕ) < hit {a} w} := by
    ext w; change ((t : WithTop ℕ) < cover w) ↔ _; rw [cover_tail]
    simp only [ne_eq, eq_univ_iff_forall, Set.mem_iUnion, Set.mem_ofPred_eq]; push Not
    apply exists_congr; intro a; rw [lt_hittingAfter_coord_iff]; simp [mem_seen]
  rw [eq]; exact MeasurableSet.iUnion (fun a ↦ measurableSet_lt_hittingAfter_coord _ _)

private lemma edge_diff (w : Ω) (a : V) (t : ℕ) :
    (if a ∉ seen w t ∧ a + 1 ∈ seen w t then (1 : ℝ) else 0) =
    {w : Ω | (t : WithTop ℕ) < hit {a} w}.indicator 1 w -
      {w : Ω | (t : WithTop ℕ) < hit (pairSet a) w}.indicator 1 w := by
  have s : (t : WithTop ℕ) < hit {a} w ↔ a ∉ seen w t := by
    rw [lt_hittingAfter_coord_iff]; simp [mem_seen]
  have p : (t : WithTop ℕ) < hit (pairSet a) w ↔ a ∉ seen w t ∧ a + 1 ∉ seen w t := by
    rw [lt_hittingAfter_coord_iff]; simp [mem_seen, pairSet, forall_and]
  by_cases h : a ∈ seen w t <;> by_cases j : a + 1 ∈ seen w t <;> simp [Set.indicator, s, p, h, j]

/-- **Finite-time cover tail from adjacent hitting tails.** The noncoverage
probability at time $t$ is the sum over $a$ of the probability of missing $a$ minus
the probability of missing both $a$ and $a+1$. Count only clockwise edges $a\to a+1$:
before coverage the visited vertices form one arc, and exactly one such edge enters it
from an unvisited vertex. Counting both directions would count this boundary twice.

Source: finite-tail identity derived here using the interval observation of LPW,
[§11.1, Example 11.1, p. 150](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=166). -/
public theorem tail_formula (x : V) (t : ℕ) :
    (law x).real {w | (t : WithTop ℕ) < cover w} = ∑ a : V, (
      (law x).real {w | (t : WithTop ℕ) < hittingAfter (fun k (v : Ω) ↦ v k) {a} 0 w} -
      (law x).real {w | (t : WithTop ℕ) < hittingAfter (fun k (v : Ω) ↦ v k) {a, a + 1} 0 w}) := by
  let H (A : Set V) := {w : Ω | (t : WithTop ℕ) < hit A w}
  have point (w : Ω) (ok : legal w) : {w : Ω | (t : WithTop ℕ) < cover w}.indicator (1 : Ω → ℝ) w =
      ∑ a : V, ((H {a}).indicator 1 w - (H (pairSet a)).indicator 1 w) := by
    simp_rw [show ∀ a : V, (H {a}).indicator 1 w - (H (pairSet a)).indicator 1 w = _
      from fun a ↦ (edge_diff w a t).symm]
    simp only [sum_boole]
    rw [show (univ.filter _).card = (edgeStart w t).card from rfl, arc_count ok]
    simp [Set.indicator, cover_tail]
  rw [← integral_indicator_one (measurable_tail t)]
  have e := integral_congr_ae ((ae_legal x).mono (fun w h ↦ point w h))
  have hm (A : Set V) : MeasurableSet (H A) := measurableSet_lt_hittingAfter_coord A t
  have hint (A : Set V) : Integrable ((H A).indicator (1 : Ω → ℝ)) (law x) :=
    (integrable_const 1).indicator (hm A)
  have hint2 (a : V) : Integrable (fun w ↦ (H {a}).indicator (1 : Ω → ℝ) w -
      (H (pairSet a)).indicator 1 w) (law x) :=
    (hint _).sub (hint _)
  rw [e, integral_finsetSum _ (fun a _ ↦ hint2 a)]
  apply sum_congr rfl; intro a _
  rw [integral_sub (hint _) (hint _), integral_indicator_one (hm _),
    integral_indicator_one (hm _)]; rfl

private lemma series (x : V) (A : Set V) {a : V} (ha : a ∈ A) :
    HasSum (fun t : ℕ ↦ (law x).real {w | (t : WithTop ℕ) < hit A w})
      (∫⁻ w, ENat.toENNReal (hit A w) ∂law x).toReal := by
  have fin := (lintegral_hittingAfter_unique (chain n) A (fun _ ↦ enters ha)).1 x
  have eq := lintegral_enat_eq_tsum (law x) (T := hit A) (measurableSet_lt_hittingAfter_coord A)
  change (∫⁻ w, ENat.toENNReal (hit A w) ∂law x) = _ at eq
  rw [eq, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
  exact ENNReal.hasSum_toReal (eq ▸ fin.ne)
private lemma saved (a x : V) : pot a x - twoPot a x = (d x a : ℝ) := by
  have neg : d x a = if x = a then 0 else n + 3 - d a x := by
    unfold d; rw [show a - x=-(x - a) by abel, Fin.val_neg]; simp only [sub_eq_zero]
  by_cases e : x = a
  · subst x; simp [pot, twoPot, d]
  · have k := d_lt a x; have k1 : 1 ≤ d a x := by have := mt (dz a x).mp e; omega
    rw [neg, ite_eq_right e, Nat.cast_sub (by omega)]; simp [pot, twoPot, Nat.cast_sub k1]; ring

/-- **Mean time to cover the cycle.** Start at any vertex of the $N=n+3$ cycle and move
one step in either direction with equal probability. The cover time has expectation $N(N-1)/2$.
The extended nonnegative integral includes paths on which the cover time is infinite.

Source: LPW,
[§11.1, Example 11.1, p. 150](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=166),
crediting Lovász (1993);
[§2.1, Proposition 2.1, pp. 21–22](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=37).
The finite-tail summation argument is derived here. -/
public theorem mean_cover (x : V) : (∫⁻ w, ENat.toENNReal (cover w) ∂law x) =
    ENNReal.ofReal (((n : ℝ) + 3) * (n + 2) / 2) := by
  let F (A : Set V) (t : ℕ) := (law x).real {w | (t : WithTop ℕ) < hit A w}
  have sub (a : V) : HasSum (fun t ↦ F {a} t - F (pairSet a) t) (d x a : ℝ) := by
    rw [← saved, ← mean_one, ← mean_two]
    exact (series x _ (Set.mem_singleton _)).sub (series x _ (a := a) (by simp [pairSet]))
  have sum := hasSum_sum (s := univ) (fun a _ ↦ sub a)
  have val : (∑ a : V, (d x a : ℝ)) = ((n : ℝ) + 3) * (n + 2) / 2 := by
    have e := (Equiv.subRight x).sum_comp (fun a : V ↦ (a.val : ℝ))
    rw [show (∑ a : V, (d x a : ℝ)) = ∑ a : V, (a.val : ℝ) from e,
      Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ))]
    have h := sum_range_id_mul_two (n + 3)
    exact_mod_cast (show (∑ i ∈ range (n + 3), (i : ℝ)) = ((n : ℝ) + 3) * (n + 2) / 2 by
      have t : (∑ i ∈ range (n + 3), (i : ℝ)) * 2 = ((n + 3 : ℕ) : ℝ) * ((n + 3 - 1 : ℕ) : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]
          using congrArg (fun m : ℕ ↦ (m : ℝ)) h
      push_cast at t; linarith only [t])
  rw [val] at sum
  have out : HasSum (fun t : ℕ ↦ (law x).real {w | (t : WithTop ℕ) < cover w})
    (((n : ℝ) + 3) * (n + 2) / 2) :=
    sum.congr_fun (fun t ↦ tail_formula x t)
  rw [lintegral_enat_eq_tsum (law x) (measurable_tail (n := n)), ← out.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) out.summable]
  exact tsum_congr (fun t ↦ (ofReal_measureReal (measure_ne_top _ _)).symm)

/-- **Event that a vertex is the last discovery.** The vertex is reached at a finite
time, has not been visited before then, and all other vertices have already been seen.
This definition refers to the same path used for the cover time.

Source: LPW, [Exercise 6.10, p. 86](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=102). -/
@[expose] public def Last (a : V) : Set Ω :=
  {w | ∃ k : ℕ, w k = a ∧ (∀ j < k, w j ≠ a) ∧ ∀ z ≠ a, ∃ j < k, w j = z}

private lemma first_before (a b : V) {w : Ω} {k : ℕ} (atA : w k = a) (before : ∀ j < k, w j ≠ a) :
    w ∈ first ({a, b} : Set V) a ↔ ¬ ∃ j < k, w j = b := by
  constructor
  · rintro ⟨u, hu, wu⟩ ⟨j, hj, eq⟩; obtain ⟨_, no⟩ := (hittingAfter_coord_eq_coe_iff _ w u).mp hu
    have ku : k ≤ u := by by_contra! us; exact before u us wu
    exact no j (by omega) (by simp [eq])
  · intro h; refine ⟨k, (hittingAfter_coord_eq_coe_iff _ w k).mpr ⟨by simp [atA], ?_⟩, atA⟩
    intro j hj; simp [before j hj, show w j ≠ b from fun e ↦ h ⟨j, hj, e⟩]

private lemma right_first (a : V) {w : Ω} {k : ℕ} (atA : w k = a) (before : ∀ j < k, w j ≠ a) :
    w ∈ first (pairSet (a - 1)) (a - 1) ↔ ∃ j < k, w j = a - 1 := by
  have eq : pairSet (a - 1) = ({a, a - 1} : Set V) := by simp [pairSet, Set.pair_comm]
  rw [eq]; constructor
  · rintro ⟨u, hu, wu⟩; refine ⟨u, ?_, wu⟩
    obtain ⟨_, no⟩ := (hittingAfter_coord_eq_coe_iff _ w u).mp hu
    have ne : a - 1 ≠ a := fun e ↦ one_ne_zero (sub_eq_self.mp e)
    rcases lt_trichotomy u k with h | rfl | h
    · exact h
    · exact (ne (wu.symm.trans atA)).elim
    · exact (no k h (by simp [atA])).elim
  · rintro ⟨j, hj, wb⟩
    let P (u : ℕ) := w u = a - 1
    have ex : ∃ u, P u := ⟨j, wb⟩
    have l := Nat.find_min' ex wb; have atB := Nat.find_spec ex
    refine ⟨Nat.find ex, (hittingAfter_coord_eq_coe_iff _ w _).mpr ⟨Or.inr atB, ?_⟩, atB⟩
    intro z hz; exact fun mem ↦ mem.elim (before _ (by omega)) (Nat.find_min ex hz)

private lemma last_iff (a : V) {w : Ω} {k : ℕ} (ok : legal w)
    (atA : w k = a) (before : ∀ j < k, w j ≠ a) :
    w ∈ Last a ↔ (∃ j < k, w j = a - 1) ∧ ∃ j < k, w j = a + 1 := by
  have lm : a - 1 ≠ a := fun e ↦ one_ne_zero (sub_eq_self.mp e)
  have rp : a + 1 ≠ a := fun e ↦ one_ne_zero (add_eq_left.mp e)
  constructor
  · rintro ⟨t, wt, no, all⟩
    have e : t = k := by
      rcases lt_trichotomy t k with h | h | h; exacts [(before _ h wt).elim, h, (no _ h atA).elim]
    subst t; exact ⟨all _ lm, all _ rp⟩
  · rintro ⟨⟨i, hi, wi⟩, ⟨j, hj, wj⟩⟩; refine ⟨k, atA, before, ?_⟩; intro z nz
    let t := k - 1
    have miss : a ∉ seen w t := by
      rw [mem_seen]; rintro ⟨b, hb, wb⟩; exact before b (by dsimp [t] at hb; omega) wb
    have s1 : a + 1 ∈ seen w t := (mem_seen ..).mpr ⟨j, by dsimp [t]; omega, wj⟩
    have s2 : a - 1 ∈ seen w t := (mem_seen ..).mpr ⟨i, by dsimp [t]; omega, wi⟩
    have pred : d a (a - 1) = n + 2 := by
      have h := dr a (a - 1); rw [sub_add_cancel] at h
      have zero := (dz a a).mpr rfl; rw [zero] at h; split_ifs at h; omega
    obtain ⟨i, le, eq⟩ := (mem_seen ..).mp
      (between ok miss s1 s2 (z := z) (by rw [(d1 ..).mpr rfl]; have := mt (dz ..).mp nz; omega)
        (by rw [pred]; have := d_lt a z; omega))
    exact ⟨i, by dsimp [t] at le; omega, eq⟩

private lemma compare {a x : V} (hx : x ≠ a) {w : Ω} (ok : legal w)
    (start : w 0 = x) (finite : hit {a} w < ⊤) :
    (w ∈ Last a ↔ w ∈ first (pairSet (a - 1)) (a - 1) ∧ w ∉ first (pairSet a) a) ∧
    (w ∈ first (pairSet a) a → w ∈ first (pairSet (a - 1)) (a - 1)) := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp finite.ne
  have h := (hittingAfter_coord_eq_coe_iff {a} w k).mp hk.symm
  have atA : w k = a := h.1
  have before : ∀ j < k, w j ≠ a := h.2
  have alt : (∃ j < k, w j = a - 1) ∨ ∃ j < k, w j = a + 1 := by
    cases k with
    | zero => exact (hx (start.symm.trans atA)).elim
    | succ k => rcases ok k with u|u
                · left; refine ⟨k, by omega, ?_⟩; rw [← atA, u]; abel
                · right; refine ⟨k, by omega, ?_⟩; rw [← atA, u]; abel
  rw [last_iff a ok atA before, right_first a atA before,
    show pairSet a = ({a, a + 1} : Set V) from rfl,
    first_before a (a + 1) atA before]
  simp only [not_not, iff_self, true_and]; exact alt.resolve_right

/-- **Uniform last discovery.** On the fair $N=n+3$ cycle, started at $x$, the last
new vertex is never $x$ and every $a\ne x$ is last with probability $1/(N-1)$.
The time and the last vertex are not asserted to be independent.

Source: LPW, [Exercise 6.10, p. 86](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=102),
with the gambler's-ruin entrance probabilities of
[Proposition 2.1, p. 21](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=37). -/
public theorem last_probability (x a : V) : (law x).real (Last a) =
    if a = x then 0 else 1 / ((n : ℝ) + 2) := by
  classical
  by_cases eq : a = x
  · subst a; rw [ite_eq_left rfl, measureReal_def]; have no : law x (Last x) = 0 := by
      apply measure_mono_null (t := {w : Ω | w 0 ≠ x}) _
        (ae_iff.mp (ae_eval_zero_markovChainMeasure (chain n) x))
      intro w hw start; revert hw
      rintro ⟨t, _, nt, all⟩; by_cases z : t = 0
      · obtain ⟨j, lt, _⟩ := all (x + 1) (fun h ↦ one_ne_zero (add_eq_left.mp h)); omega
      · exact nt 0 (Nat.pos_of_ne_zero z) start
    rw [no, ENNReal.toReal_zero]
  rw [ite_eq_right eq]
  let B := first (pairSet (a - 1)) (a - 1); let A := first (pairSet a) a
  have both := ((ae_legal x).and
    ((ae_eval_zero_markovChainMeasure (chain n) x).and (visits a x))).mono
    (fun w h ↦ compare (Ne.symm eq) h.1 h.2.1 h.2.2)
  have diff : Last a =ᵐ[law x] B \ A := both.mono (fun _ h ↦ h.1)
  have cap : B ∩ A =ᵐ[law x] A := both.mono (fun w h ↦ (and_iff_right_of_imp h.2))
  rw [measureReal_congr diff]
  have dis := measureReal_inter_add_sdiff (μ := law x) (s := B) (first_meas (pairSet a) a)
  change (law x).real (B ∩ A) + (law x).real (B \ A) = (law x).real B at dis
  rw [measureReal_congr cap, first_left, first_left] at dis
  have eqf : frac (a - 1) x - frac a x = 1 / ((n : ℝ) + 2) := by
    by_cases h : x = a - 1
    · subst x; have k : d a (a - 1) = n + 2 := by
        have r := dr a (a - 1); rw [sub_add_cancel, (dz ..).mpr rfl] at r; split_ifs at r; omega
      rw [frac, ite_eq_left rfl, frac, ite_eq_right (Ne.symm eq), k]; push_cast; field_simp; ring
    · have notlast : d a x ≠ n + 2 := by
        intro l; have e : x + 1 = a := (dz ..).mp (by rw [dr, ite_eq_left l])
        apply h; rw [← e]; abel
      rw [frac, ite_eq_right h, frac, ite_eq_right (Ne.symm eq),
        shift_d, dr, ite_eq_right notlast]; push_cast; ring
  linarith

/-- **Survival recursion for a target set.** Starting inside $A$ counts as hitting
at time zero. Otherwise take the average at the two neighbors for one fewer step.

Source: first-step recurrence derived here from LPW,
[§2.1, Proposition 2.1](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=37). -/
@[expose] public def avoid (A : Finset V) : ℕ → V → ℝ
  | 0, x => if x ∈ A then 0 else 1
  | t + 1, x => if x ∈ A then 0 else (avoid A t (x + 1) + avoid A t (x - 1)) / 2

/-- **Exact finite-time hitting tail.** The recursion `avoid` evaluates the probability
that the cycle walk has avoided its target set through time $t$, inclusive.

Source: first-step argument derived here from LPW,
[§2.1, Proposition 2.1](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=37). -/
public theorem avoid_prob (A : Finset V) (t : ℕ) (x : V) :
    (law x).real {w | (t : WithTop ℕ) < hittingAfter (fun j (v : Ω) ↦ v j) (A : Set V) 0 w}
      = avoid A t x := by
  let E (j : ℕ) := {w : Ω | (j : WithTop ℕ) < hit (A : Set V) w}
  have mem (j) (w : Ω) : w ∈ E j ↔ ∀ s ≤ j, w s ∉ A := lt_hittingAfter_coord_iff _ _ _
  change (law x).real (E t) = _
  induction t generalizing x with
  | zero =>
    by_cases h : x ∈ A
    · rw [avoid, ite_eq_left h, measureReal_def, measure_congr_of_eval_zero (chain n) x
        (F := ∅) (by intro w hw; simp [mem, hw, h])]; simp
    · rw [avoid, ite_eq_right h, measureReal_def, measure_congr_of_eval_zero (chain n) x
        (F := Set.univ) (by intro w hw; simp [mem, hw, h])]; simp
  | succ t ih =>
    by_cases h : x ∈ A
    · rw [avoid, ite_eq_left h, measureReal_def,
        measure_eq_zero_of_eval_zero (chain n) x
          (by intro w hw z; exact (mem _ w).mp hw 0 (by omega) (z ▸ h))]; rfl
    · rw [avoid, ite_eq_right h, measureReal_def,
        measure_congr_of_eval_zero (chain n) x (F := shiftPath 1 ⁻¹' E t) (by
        intro w hw; change w ∈ E (t + 1) ↔ shiftPath 1 w ∈ E t; rw [mem, mem]; constructor
        · intro miss s hs; exact miss (1 + s) (by omega)
        · intro miss s hs; cases s with
          | zero => simpa [hw] using h
          | succ s => simpa [shiftPath, Nat.add_comm] using miss s (by omega))]
      rw [measureReal_preimage_shiftPath_one (chain n) x (measurableSet_lt_hittingAfter_coord _ _)]
      change (∑ y, (chain n).prob x y * (law y).real (E t)) = _; simp_rw [ih]; exact average _ _

/-- **Cover tail by finite recursion.** Summing $\Pr_x(\tau_a>t)-\Pr_x(\tau_{\{a,a+1\}}>t)$
over the vertices gives $\Pr_x(T>t)$. The recursion `avoid` evaluates each hitting tail
through time $t$, including time zero. The formula works for both odd and even cycle sizes.

Source: derived here from `tail_formula` and the first-step rule for the cycle in LPW,
[§11.1, Example 11.1](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=166). -/
public theorem finite_tail (x : V) (t : ℕ) : (law x).real {w | (t : WithTop ℕ) < cover w} =
    ∑ a : V, (avoid {a} t x - avoid {a, a + 1} t x) := by
  rw [tail_formula]; apply sum_congr rfl; intro a _
  simpa only [coe_singleton, coe_insert] using
    congrArg₂ (· - ·) (avoid_prob {a} t x) (avoid_prob {a, a + 1} t x)

/-- **Last discovery on a path.** Read the vertex at the cover time; the value on a
path that never covers is its starting vertex. Such paths have probability zero.

Source: LPW, [Exercise 6.10, p. 86](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=102). -/
@[expose] public def lastVertex (w : Ω) := w ((cover w).untopD 0)

/-- **The walk covers almost surely.** From every starting vertex, almost every path
visits all vertices in finite time. This time can depend on the path, even on a fixed cycle.

Source: finite hitting on the cycle of LPW,
[§11.1, Example 11.1](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=166). -/
public theorem ae_cover_finite (x : V) : ∀ᵐ w ∂law x, cover w < ⊤ := by
  filter_upwards [ae_all_iff.mpr (fun z : V ↦ visits z x)] with w h
  unfold cover; exact Finset.sup_lt_iff (by simp : (⊥ : WithTop ℕ) < ⊤) |>.mpr (fun z _ ↦ h z)
private lemma covered (w : Ω) (k : ℕ) : cover w ≤ (k : WithTop ℕ) ↔ ∀ a : V, ∃ j ≤ k, w j = a := by
  have e := not_congr (cover_tail w k); simpa [not_lt, eq_univ_iff_forall, mem_seen] using e
private lemma fiber {w : Ω} {k : ℕ} (eq : cover w = k) (a : V) : w ∈ Last a ↔ w k = a := by
  have all := (covered w k).mp eq.le
  constructor
  · rintro ⟨t, wt, miss, others⟩
    obtain ⟨j, jk, wj⟩ := all a; have tk : t ≤ k := by by_contra! h; exact miss j (by omega) wj
    have h : cover w ≤ (t : WithTop ℕ) := (covered w t).mpr (fun z ↦ by
      by_cases e : z = a
      · exact ⟨t, le_rfl, wt.trans e.symm⟩
      · obtain ⟨b, hb, wb⟩ := others z e; exact ⟨b, hb.le, wb⟩)
    rw [eq] at h; have : k ≤ t := by exact_mod_cast h
    exact (show k = t by omega) ▸ wt
  · intro wk; refine ⟨k, wk, ?_, ?_⟩
    · intro j jk wj; obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k - 1, by omega⟩
      have h : cover w ≤ (u : WithTop ℕ) := (covered w u).mpr (fun z ↦ by
        obtain ⟨b, hb, wb⟩ := all z; rcases Nat.lt_or_eq_of_le hb with lt | rfl
        · exact ⟨b, by omega, wb⟩
        · exact ⟨j, by omega, wj.trans (wk.symm.trans wb)⟩)
      rw [eq] at h; exact (show ¬ u + 1 ≤ u by omega) (by exact_mod_cast h)
    · intro z ne; obtain ⟨b, h, wb⟩ := all z; rcases Nat.lt_or_eq_of_le h with lt | rfl
      · exact ⟨b, lt, wb⟩
      · exact (ne (wb.symm.trans wk)).elim

/-- **Law of the last new vertex.** Under the cycle path measure the vertex observed
at the cover time has Mathlib's uniform measure on every vertex except the starting
one. This is an identity of probability laws, not just a symmetry of the two neighbors.

Source: LPW, [Exercise 6.10, p. 86](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=102). -/
public theorem last_law (x : V) :
    HasLaw lastVertex (Measure.uniformOfFinset (univ.erase x)) (law x) := by
  have mc : Measurable (cover (n := n)) := by
    apply measurable_of_Iic; intro i; cases i using WithTop.recTopCoe with
    | top => simp
    | coe i =>
      change MeasurableSet {w : Ω | cover w ≤ (i : WithTop ℕ)}
      simpa only [Set.compl_ofPred, not_lt] using (measurable_tail (n := n) i).compl
  have ml : Measurable (lastVertex (n := n)) := by
    let f (p : Ω × ℕ) := p.1 p.2
    have mf : Measurable f := measurable_from_prod_countable_left (fun i ↦ measurable_pi_apply i)
    exact mf.comp (measurable_id.prodMk ((WithTop.measurable_untopD 0).comp mc))
  refine ⟨ml.aemeasurable, Measure.ext_of_singleton fun a ↦ ?_⟩
  rw [Measure.map_apply ml (measurableSet_singleton _), Measure.uniformOfFinset_apply_singleton]
  have eq : lastVertex ⁻¹' {a} =ᵐ[law x] Last a := by
    filter_upwards [ae_cover_finite x] with w finite
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp finite.ne
    change lastVertex w = a ↔ w ∈ Last a; rw [lastVertex, ← hk]; exact (fiber hk.symm a).symm
  rw [measure_congr eq, ← ofReal_measureReal (measure_ne_top _ _), last_probability,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  by_cases h : a = x <;> simp [h, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity : 0 < (n : ℝ) + 2),
    ENNReal.ofReal_add (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) ≤ 2)]

end MathlibExt.Probability.CycleCover
