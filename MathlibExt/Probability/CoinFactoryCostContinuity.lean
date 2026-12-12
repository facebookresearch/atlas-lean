/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Continuity of a sequential coin factory from its sampling cost

Use the same uniform random number for each pair of flips. A difference of decisions requires
a first disagreement while their common prefix is still undecided. The uniform coordinate
which separates the two flips is independent of that prefix, even for unbounded running times.
-/

noncomputable section

namespace ProbabilityTheory.CoinCost

open MeasureTheory Filter Set Function
open scoped NNReal ENNReal unitInterval symmDiff Topology

private abbrev seqLaw (p : unitInterval) :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p

/-- **Irreversible sequential coin rule.** On the first $n$ bits the table may accept,
reject, or request the next bit. A decision, once made, must be kept on every continuation.
The tables do not take the unknown coin bias as an argument.

Source: Ş. Nacu and Y. Peres, *Fast simulation of new coins from old*,
[§2, pp. 4–5](https://arxiv.org/pdf/math/0309222v5#page=4), for nested decision events. -/
public structure Rule where
  /-- Decision on an ordered prefix, with no decision represented by `none`. -/
  inspect : (n : ℕ) → (Fin n → Bool) → Option Bool
  /-- Reading one additional bit preserves every terminal answer. -/
  keep : ∀ (n : ℕ) (x : ℕ → Bool) (b : Bool), inspect n (fun i ↦ x i) = some b →
    inspect (n + 1) (fun i ↦ x i) = some b

private abbrev st (R : Rule) (n : ℕ) (x : ℕ → Bool) := R.inspect n (fun i ↦ x i)
private abbrev live (R : Rule) (n : ℕ) := {x : ℕ → Bool | st R n x = none}
private abbrev yes (R : Rule) (n : ℕ) := {x : ℕ → Bool | st R n x = some true}
private abbrev accepts (R : Rule) := ⋃ n, yes R n

/-- **Probability of eventual acceptance.** Under iid flips of bias $p$, count the streams
on which the table accepts at some finite inspection. A nonterminating stream is not an
acceptance. For an almost surely terminating factory this is its output bias.

Source: Nacu and Peres, [§§1–2, pp. 1–4](https://arxiv.org/pdf/math/0309222v5#page=4). -/
@[expose] public def response (R : Rule) (p : unitInterval) : ℝ :=
  (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false p)).real
    (⋃ n, {x : ℕ → Bool | R.inspect n (fun i ↦ x i) = some true})

/-- **Expected number of flips requested.** Sum the probability that the rule is still
undecided after $n$ flips over $n\ge0$. An infinite expected running time is allowed.

Source: Nacu and Peres,
[§2, p. 4; §5, Proposition 23, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20),
for the stopping tail and cost. -/
@[expose] public def cost (R : Rule) (p : unitInterval) : ℝ≥0∞ :=
  ∑' n, Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false p)
    {x : ℕ → Bool | R.inspect n (fun i ↦ x i) = none}

local instance : MeasurableSpace (Option Bool) := ⊤
local instance : DiscreteMeasurableSpace (Option Bool) := ⟨fun _ ↦ trivial⟩

private lemma stateMeas (R : Rule) (n : ℕ) : Measurable (st R n) :=
  (measurable_of_countable (R.inspect n)).comp
    (.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ))

private lemma keep_to (R : Rule) (x : ℕ → Bool) {i n : ℕ} (le : i ≤ n) {b : Bool}
    (h : st R i x = some b) : st R n x = some b := by
  induction n, le using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact R.keep n x b ih

private abbrev shared := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)
private def flip (p u : unitInterval) : Bool := decide (u ≤ p)
private abbrev toss (p : unitInterval) (u : ℕ → unitInterval) (n : ℕ) := flip p (u n)

private lemma mflip (p : unitInterval) : Measurable (flip p) := by
  apply measurable_to_countable'; intro b; cases b
  · exact (show flip p ⁻¹' {false} = Ioi p by ext; simp [flip]).symm ▸ measurableSet_Ioi
  · exact (show flip p ⁻¹' {true} = Iic p by ext; simp [flip]).symm ▸ measurableSet_Iic

private lemma flipLaw (p : unitInterval) : volume.map (flip p) = bernoulliMeasure true false p := by
  apply Measure.ext_of_singleton; intro b
  rw [Measure.map_apply (mflip p) (measurableSet_singleton _)]
  cases b
  · rw [show flip p ⁻¹' {false} = Ioi p by ext; simp [flip], unitInterval.volume_Ioi]
    rw [← ofReal_measureReal (μ := bernoulliMeasure true false p) (s := {false})]; simp
  · rw [show flip p ⁻¹' {true} = Iic p by ext; simp [flip], unitInterval.volume_Iic]
    rw [← ofReal_measureReal (μ := bernoulliMeasure true false p) (s := {true})]; simp

private lemma coupled (p : unitInterval) : MeasurePreserving (toss p) shared (seqLaw p) := by
  refine ⟨.of_eval (fun n : ℕ ↦ (mflip p).comp (measurable_pi_apply n)), ?_⟩
  simpa only [flipLaw] using (Measure.infinitePi_map_pi
    (fun _ : ℕ ↦ (volume : Measure unitInterval))
    (f := fun _ ↦ flip p) (fun _ ↦ mflip p))

private lemma mismatch (p q : unitInterval) : {u | flip p u ≠ flip q u} = uIoc p q := by
  ext u; rcases le_total p q with h | h
  · rw [uIoc_of_le h]; simp [flip]; grind
  · rw [uIoc_of_ge h]; simp [flip]; grind

private abbrev past (R : Rule) (p q : unitInterval) (n : ℕ) :=
  {u : ℕ → unitInterval | (∀ j < n, toss p u j = toss q u j) ∧ st R n (toss p u) = none}
private abbrev separate (R : Rule) (p q : unitInterval) (n : ℕ) :=
  past R p q n ∩ Function.eval n ⁻¹' uIoc p q

private lemma state_eq (R : Rule) {x y : ℕ → Bool} {n : ℕ} (h : ∀ j < n, x j = y j) :
    st R n x = st R n y := congrArg (R.inspect n) (funext fun i ↦ h i i.isLt)

private lemma separate_of_diff (R : Rule) (p q : unitInterval) (u : ℕ → unitInterval) {n : ℕ}
    (ne : st R n (toss p u) ≠ st R n (toss q u)) : ∃ j < n, u ∈ separate R p q j := by
  classical
  have ex : ∃ j, toss p u j ≠ toss q u j := by
    by_contra! h; exact ne (state_eq R (fun j _ ↦ h j))
  let j := Nat.find ex
  have same (i) (hi : i < j) : toss p u i = toss q u i := not_not.mp (Nat.find_min ex hi)
  have jn : j < n := by by_contra! le; exact ne (state_eq R (fun i hi ↦ same i (hi.trans_le le)))
  refine ⟨j, jn, ⟨same, ?_⟩, ?_⟩
  · cases h : st R j (toss p u) with
    | none => rfl
    | some b =>
      have hy := keep_to R _ jn.le ((state_eq R same).symm.trans h)
      exact (ne ((keep_to R _ jn.le h).trans hy.symm)).elim
  · exact mismatch p q ▸ Nat.find_spec ex

private lemma past_factor (R : Rule) (p q : unitInterval) (n : ℕ) :
    MeasurableSet (past R p q n) ∧
      shared (separate R p q n) = shared (past R p q n) * edist p q := by
  let prior := Finset.range n
  let A : Set (prior → unitInterval) := {v | (∀ i : prior, flip p (v i) = flip q (v i)) ∧
    R.inspect n (fun i ↦ flip p (v ⟨i, Finset.mem_range.mpr i.isLt⟩)) = none}
  let B : Set (({n} : Finset ℕ) → unitInterval) :=
    {v | v ⟨n, Finset.mem_singleton_self _⟩ ∈ uIoc p q}
  let hI (u : ℕ → unitInterval) (i : prior) := u i
  let hB (u : ℕ → unitInterval) (i : ({n} : Finset ℕ)) := u i
  have ma : MeasurableSet A := by
    apply MeasurableSet.inter
      (s₁ := {v : prior → unitInterval | ∀ i : prior, flip p (v i) = flip q (v i)})
      (s₂ := {v : prior → unitInterval |
        R.inspect n (fun i ↦ flip p (v ⟨i, Finset.mem_range.mpr i.isLt⟩)) = none})
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun i ↦ measurableSet_eq_fun
        ((mflip p).comp (measurable_pi_apply i)) ((mflip q).comp (measurable_pi_apply i)))
    · exact ((measurable_of_countable (R.inspect n)).comp (.of_eval fun i : Fin n ↦
        (mflip p).comp (measurable_pi_apply (⟨i, Finset.mem_range.mpr i.isLt⟩ : prior))))
        (measurableSet_singleton _)
  have mb : MeasurableSet B :=
    measurable_pi_apply (⟨n, Finset.mem_singleton_self _⟩ : ({n} : Finset ℕ)) measurableSet_uIoc
  have eq : past R p q n = hI ⁻¹' A := by ext u; simp [past, hI, A, st, toss, prior]
  have hm : MeasurableSet (past R p q n) :=
    eq ▸ (Measurable.of_eval fun i : prior ↦ measurable_pi_apply (i : ℕ)) ma
  have ind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ (volume : Measure unitInterval))
    (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have pair := ind.indepFun_finset prior {n} (by simp [prior]) (fun _ ↦ measurable_pi_apply _)
  have e := pair.measure_inter_preimage_eq_mul A B ma mb
  have b : shared (hB ⁻¹' B) = edist p q := by
    rw [show hB ⁻¹' B = Function.eval n ⁻¹' uIoc p q from rfl,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval)) n
        ).measure_preimage measurableSet_uIoc.nullMeasurableSet,
      unitInterval.volume_uIoc, edist_comm]
  exact ⟨hm, by change shared (past R p q n ∩ hB ⁻¹' B) = _; rw [eq, ← b]; exact e⟩

private lemma live_meas (R : Rule) (n : ℕ) : MeasurableSet (live R n) :=
  stateMeas R n (measurableSet_singleton _)

private lemma yes_meas (R : Rule) (n : ℕ) : MeasurableSet (yes R n) :=
  stateMeas R n (measurableSet_singleton _)

private lemma disj (R : Rule) (p q : unitInterval) : Pairwise (Disjoint on separate R p q) := by
  intro i j ne; apply Set.disjoint_left.mpr; intro u hi hj
  have bad {k : ℕ} (h : u ∈ separate R p q k) : toss p u k ≠ toss q u k :=
    (show u k ∈ {v | flip p v ≠ flip q v} from mismatch p q ▸ h.2)
  rcases lt_or_gt_of_ne ne with h | h
  · exact bad hi (hj.1.1 i h)
  · exact bad hj (hi.1.1 j h)

private lemma sep_meas (R : Rule) (p q : unitInterval) (n : ℕ) : MeasurableSet (separate R p q n) :=
  (past_factor R p q n).1.inter ((measurable_pi_apply n) measurableSet_uIoc)

/-- **Exposure to a first mismatch.** Couple flips of biases $p,q$ using the same iid uniform
thresholds. Sum over $n$ the chance that the first $n$ flips match and that their common
prefix requests another flip. At $p=q$ this is the ordinary expected input cost.

Source: defined here for a coupling refinement of Nacu and Peres,
[§5, Proposition 23, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20). -/
@[expose] public def matchedCost (R : Rule) (p q : unitInterval) : ℝ≥0∞ :=
  ∑' n, Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval))
    {u | (∀ j < n, decide (u j ≤ p) = decide (u j ≤ q)) ∧
      R.inspect n (fun i ↦ decide (u i ≤ p)) = none}

/-- **First-mismatch probability and the two marginal costs.** Under the common-uniform
coupling, the probability of ever reading a differing bit while the common prefix is still
undecided is exactly $|p-q|$ times its matched exposure. That exposure is no larger than
either bias's own expected cost. No almost-sure termination hypothesis is needed.

Source: proved here for the sequential coin rules of Nacu and Peres,
[§2, pp. 4–5; §5, Proposition 23, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20). -/
public theorem first_mismatch (R : Rule) (p q : unitInterval) :
    let U := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)
    let X (b : unitInterval) (u : ℕ → unitInterval) (i : ℕ) : Bool := decide (u i ≤ b)
    U {u | ∃ n : ℕ, (∀ i < n, X p u i = X q u i) ∧
      R.inspect n (fun i ↦ X p u i) = none ∧ X p u n ≠ X q u n} =
      edist p q * matchedCost R p q ∧ matchedCost R p q ≤ min (cost R p) (cost R q) := by
  have upper (a b : unitInterval) : matchedCost R a b ≤ cost R a := by
    apply tsum_le_tsum; intro n
    change shared (past R a b n) ≤ seqLaw a (live R n)
    rw [← (coupled a).measure_preimage (live_meas R n).nullMeasurableSet]
    exact measure_mono fun u h ↦ h.2
  have sym : matchedCost R p q = matchedCost R q p := by
    apply tsum_congr; intro n; congr 1; ext u
    change ((∀ i < n, toss p u i = toss q u i) ∧ _) ↔ _
    constructor <;> rintro ⟨h, e⟩
    · exact ⟨fun i hi ↦ (h i hi).symm, (state_eq R h).symm.trans e⟩
    · exact ⟨fun i hi ↦ (h i hi).symm, (state_eq R h).symm.trans e⟩
  refine ⟨?_, le_min (upper p q) (sym ▸ upper q p)⟩
  have ev : {u | ∃ n, (∀ i < n, toss p u i = toss q u i) ∧
      st R n (toss p u) = none ∧ toss p u n ≠ toss q u n} =
      ⋃ n, separate R p q n := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; apply exists_congr; intro n
    change _ ↔ (_ ∧ _) ∧ u n ∈ uIoc p q; rw [← mismatch]; exact and_assoc.symm
  calc _ = shared (⋃ n, separate R p q n) := congrArg shared ev
       _ = _ := by
         rw [measure_iUnion (disj R p q) (sep_meas R p q)]
         simp_rw [(past_factor R p q _).2]; rw [ENNReal.tsum_mul_right, mul_comm]; rfl

private lemma abs_event_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A B : Set Ω) : ENNReal.ofReal |μ.real A - μ.real B| ≤ μ (A ∆ B) := by
  rw [← ofReal_measureReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal; rw [abs_le]; constructor
  · have h := (le_measureReal_sdiff (μ := μ) (s₁ := B) (s₂ := A)).trans
      (measureReal_mono (show B \ A ⊆ A ∆ B from fun _ h ↦ Or.inr h)); linarith
  · exact (le_measureReal_sdiff (μ := μ) (s₁ := A) (s₂ := B)).trans
      (measureReal_mono (show A \ B ⊆ A ∆ B from fun _ h ↦ Or.inl h))

private lemma sep_sum_le (R : Rule) (a b : unitInterval) (n : ℕ) :
    shared (⋃ i ∈ Finset.range n, separate R a b i) ≤
      edist a b * ∑ i ∈ Finset.range n, seqLaw a (live R i) := by
  rw [measure_biUnion_finset ((disj R a b).set_pairwise _) (fun i _ ↦ sep_meas R a b i),
    Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _; rw [(past_factor R a b i).2, mul_comm]
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [← (coupled a).measure_preimage (live_meas R i).nullMeasurableSet]
  exact measure_mono fun _ h ↦ h.2

/-- **Finite-truncation change-of-bias bound.** Truncate the rule at depth $n$, treating
an unresolved prefix as not accepted. The change in acceptance probability is at most
$|p-q|$ times the smaller expected number of flips actually used before that cap.

Source: the stopped-prefix coupling bound is derived here for the cost-continuity question
in Nacu and Peres, [§5, Proposition 23, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20). -/
public theorem capped_response_bound (R : Rule) (p q : unitInterval) (n : ℕ) :
    let P (r : unitInterval) := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false r
    let A := {x : ℕ → Bool | R.inspect n (fun i ↦ x i) = some true}
    let C (r : unitInterval) := ∑ i ∈ Finset.range n, P r {x | R.inspect i (fun j ↦ x j) = none}
    ENNReal.ofReal |(P p).real A - (P q).real A| ≤ edist p q * min (C p) (C q) := by
  let C (r : unitInterval) := ∑ i ∈ Finset.range n, seqLaw r (live R i)
  have one (a b : unitInterval) :
      ENNReal.ofReal |(seqLaw a).real (yes R n) - (seqLaw b).real (yes R n)| ≤
        edist a b * C a := by
    let A := toss a ⁻¹' yes R n
    let B := toss b ⁻¹' yes R n
    have subset : A ∆ B ⊆ ⋃ i ∈ Finset.range n, separate R a b i := by
      intro u h; have diff : st R n (toss a u) ≠ st R n (toss b u) := by
        rcases h with h | h <;> rintro e
        · exact h.2 (e.symm.trans h.1)
        · exact h.2 (e.trans h.1)
      obtain ⟨i, hi, mem⟩ := separate_of_diff R a b u diff
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hi, mem⟩⟩
    rw [← (coupled a).measureReal_preimage (yes_meas R n).nullMeasurableSet,
      ← (coupled b).measureReal_preimage (yes_meas R n).nullMeasurableSet]
    refine (abs_event_le shared A B).trans ((measure_mono subset).trans ?_)
    exact sep_sum_le R a b n
  change _ ≤ edist p q * min (C p) (C q)
  rcases le_total (C p) (C q) with h | h
  · rw [min_eq_left h]; exact one p q
  · rw [min_eq_right h, abs_sub_comm, edist_comm]; exact one q p

/-- **Expected read count, including nontermination.** Counting one read for each unresolved
prefix gives a pathwise nonnegative extended running time. Its expectation is the tail-sum
cost, and this cost is also the matched exposure when both biases are the same.

Source: the stopping-cost interpretation in Nacu and Peres,
[§2, pp. 4–5; §5, Proposition 23, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20). -/
public theorem expected_reads (R : Rule) (p : unitInterval) :
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p
    (∫⁻ x, ∑' n, (if R.inspect n (fun i ↦ x i) = none then (1 : ℝ≥0∞) else 0) ∂P) = cost R p ∧
      matchedCost R p p = cost R p := by
  let P := seqLaw p
  let F n := (live R n).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have val n x : (if st R n x = none then (1 : ℝ≥0∞) else 0) = F n x := by
    by_cases h : x ∈ live R n
    · exact (ite_eq_left h).trans (Set.indicator_of_mem h (fun _ ↦ (1 : ℝ≥0∞))).symm
    · exact (ite_eq_right h).trans (Set.indicator_of_notMem h _).symm
  constructor
  · change (∫⁻ x, ∑' n, (if st R n x = none then (1 : ℝ≥0∞) else 0) ∂P) = _
    simp_rw [val]
    rw [lintegral_tsum (fun n ↦ (measurable_const.indicator (live_meas R n)).aemeasurable)]
    apply tsum_congr; intro n; simp [lintegral_indicator (live_meas R n), P]
  · apply tsum_congr; intro n
    have eq : past R p p n = toss p ⁻¹' live R n := by ext; simp [past, live]
    change shared (past R p p n) = _
    rw [eq]; exact (coupled p).measure_preimage (live_meas R n).nullMeasurableSet

private lemma pull_prob (R : Rule) (a : unitInterval) :
    response R a = shared.real (toss a ⁻¹' accepts R) :=
  ((coupled a).measureReal_preimage (MeasurableSet.iUnion (yes_meas R)).nullMeasurableSet).symm

private lemma diff_lives (R : Rule) (p q : unitInterval) :
    (toss p ⁻¹' accepts R) ∆ (toss q ⁻¹' accepts R) ⊆ ⋃ n, separate R p q n := by
  intro u h
  have different : ∃ n, st R n (toss p u) ≠ st R n (toss q u) := by
    rcases h with h | h
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h.1
      exact ⟨n, fun eq ↦ h.2 (Set.mem_iUnion.mpr ⟨n, eq.symm.trans hn⟩)⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h.1
      exact ⟨n, fun eq ↦ h.2 (Set.mem_iUnion.mpr ⟨n, eq.trans hn⟩)⟩
  obtain ⟨n, h⟩ := different; obtain ⟨i, _, mem⟩ := separate_of_diff R p q u h
  exact Set.mem_iUnion.mpr ⟨i, mem⟩

/-- **Sharp continuity bound for the acceptance probability.** For arbitrary biases $p,q$,
$|f(p)-f(q)|$ is bounded by $|p-q|$ times the common-prefix exposure, hence by
$|p-q|\min(E_pN,E_qN)$. The statement includes endpoints and infinite costs. It applies
to unbounded rules without assuming termination at both biases.

Source: Nacu and Peres, [§5, Proposition 23, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20),
give Lipschitz continuity on compact interior intervals under uniformly bounded expected cost.
The two-point bound with constant one and the common-prefix refinement are proved here. -/
public theorem response_change_le (R : Rule) (p q : unitInterval) :
    ENNReal.ofReal |response R p - response R q| ≤ edist p q * matchedCost R p q ∧
      edist p q * matchedCost R p q ≤ edist p q * min (cost R p) (cost R q) := by
  let A := toss p ⁻¹' accepts R
  let B := toss q ⁻¹' accepts R
  refine ⟨?_, mul_le_mul_of_nonneg_left (first_mismatch R p q).2 zero_le⟩
  rw [pull_prob R p, pull_prob R q]
  refine (abs_event_le shared A B).trans ((measure_mono (diff_lives R p q)).trans ?_)
  rw [measure_iUnion (disj R p q) (sep_meas R p q)]; simp_rw [(past_factor R p q _).2]
  rw [ENNReal.tsum_mul_right, mul_comm]; exact le_rfl

/-- **A finite-cost bias controls every comparison.** If the rule has finite expected
cost at $p$, the slope of every secant from $p$ is bounded in absolute value by $E_pN$,
regardless of its expected cost at the other endpoint. In particular the response is
continuous at $p$.

Source: a pointwise refinement of the uniform statement of Nacu and Peres,
[§5, Proposition 23, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20). -/
public theorem finite_cost_at (R : Rule) (p : unitInterval) (hp : cost R p ≠ ∞) :
    (∀ q, |response R q - response R p| ≤ |(q : ℝ) - (p : ℝ)| * (cost R p).toReal) ∧
      ContinuousAt (response R) p := by
  have cone (q : unitInterval) :
      |response R q - response R p| ≤ |(q : ℝ) - (p : ℝ)| * (cost R p).toReal := by
    have H := response_change_le R q p
    have b := H.1.trans (H.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le))
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq] at b
    have conv := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp) b
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] using conv
  refine ⟨cone, ?_⟩
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨ε / ((cost R p).toReal + 1), div_pos hε (by positivity), fun q hq ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, lt_div_iff₀ (by positivity)] at hq
  rw [Real.dist_eq]; exact (cone q).trans_lt (by linarith [abs_nonneg ((q : ℝ) - (p : ℝ))])

/-- **Uniform expected cost gives the same Lipschitz constant.** On any set of biases
where expected cost is at most $K$, the output bias is $K$-Lipschitz. Neither a closed
interval nor separation from zero and one is necessary.

Source: Nacu and Peres, [§5, Proposition 23, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20),
for finite uniform cost on a compact interior interval. The explicit constant and arbitrary
bias set follow here from the two-point bound. -/
public theorem lipschitzOn_response (R : Rule) (s : Set unitInterval) (K : ℝ≥0)
    (budget : ∀ p ∈ s, cost R p ≤ K) : LipschitzOnWith K (response R) s := by
  intro p hp q hq
  have H := response_change_le R p q
  rw [edist_dist, Real.dist_eq]
  exact H.1.trans (H.2.trans (by
    rw [mul_comm]; gcongr; exact (min_le_left _ _).trans (budget p hp)))


/-- **Removing the cap recovers the full response and cost.** As the inspection depth tends
to infinity, the acceptance probabilities converge to the probability of eventual acceptance,
and the expected numbers of reads before the cap tend to the full, possibly infinite, cost.
This holds even when some streams are never decided.

Source: Nacu and Peres, [§2, pp. 4–5 and §5, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20),
for the approximation by finite inspections. Nontermination is permitted here. -/
public theorem limits_at_caps (R : Rule) (p : unitInterval) :
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p
    Tendsto (fun n ↦ P.real {x : ℕ → Bool | R.inspect n (fun i ↦ x i) = some true})
      atTop (𝓝 (response R p)) ∧
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, P {x : ℕ → Bool | R.inspect i (fun j ↦ x j) = none})
      atTop (𝓝 (cost R p)) := by
  have up : Monotone (yes R) := fun _ _ h x hx ↦ keep_to R x h hx
  have prob := tendsto_measure_iUnion_atTop (μ := seqLaw p) up
  exact ⟨(ENNReal.tendsto_toReal (measure_ne_top _ _)).comp prob,
    (CompleteLattice.summable (f := fun i ↦ seqLaw p (live R i))).tendsto_sum_tsum_nat⟩

private lemma live_anti (R : Rule) : Antitone (live R) := by
  intro i j le x h; cases e : st R i x with
  | none => exact e
  | some b => exact (Option.some_ne_none _ ((keep_to R x le e).symm.trans h)).elim

/-- **Truncated cost plus residual tail.** The full change of response from $p$ to any
$q$ is bounded by the unresolved probability at depth $n$ under $p$, plus $|p-q|$ times
the expected number of flips read before the cap under $p$. The bound uses no tail
information at $q$ and stays informative when $E_pN$ is infinite.

Source: the one-sided quantitative truncation is derived here for the setting of Nacu and
Peres, [§2, pp. 4–5; §5, Proposition 23, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20). -/
public theorem truncation_modulus (R : Rule) (p q : unitInterval) (n : ℕ) :
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p
    let U (i : ℕ) := {x : ℕ → Bool | R.inspect i (fun j ↦ x j) = none}
    ENNReal.ofReal |response R p - response R q| ≤
      P (U n) + edist p q * ∑ i ∈ Finset.range n, P (U i) := by
  let A := toss p ⁻¹' accepts R
  let B := toss q ⁻¹' accepts R
  have sub : A ∆ B ⊆ (toss p ⁻¹' live R n) ∪ (⋃ j ∈ Finset.range n, separate R p q j) := by
    intro u h; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (diff_lives R p q h)
    rcases lt_or_ge j n with lt | ge
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr lt, hj⟩⟩)
    · exact Or.inl (live_anti R ge hj.1.2)
  rw [pull_prob R p, pull_prob R q]
  refine (abs_event_le shared A B).trans ((measure_mono sub).trans
    ((measure_union_le _ _).trans ?_))
  rw [(coupled p).measure_preimage (live_meas R n).nullMeasurableSet]; gcongr
  exact sep_sum_le R p q n

/-- **Almost-sure termination at one bias implies continuity there.** If the probability
of remaining undecided forever is zero at $p$, the full response is continuous at $p$,
even without finite expected time there or termination assumptions at nearby biases.

Source: derived here from coupling and the stopping tails of Nacu and Peres,
[§2, pp. 4–5; §5, Proposition 23, p. 20](https://arxiv.org/pdf/math/0309222v5#page=20).
Their finite uniform expected-cost hypothesis gives the stronger Lipschitz conclusion. -/
public theorem continuousAt_of_terminates (R : Rule) (p : unitInterval)
    (term : Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false p)
      {x : ℕ → Bool | ∀ n, R.inspect n (fun i ↦ x i) = none} = 0) :
    ContinuousAt (response R) p := by
  have e : (⋂ n, live R n) = {x : ℕ → Bool | ∀ n, st R n x = none} := by ext; simp [live]
  have L := tendsto_measure_iInter_atTop (μ := seqLaw p) (fun n ↦ (live_meas R n).nullMeasurableSet)
    (live_anti R) ⟨0, measure_ne_top _ _⟩
  rw [e, term] at L
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨n, hn⟩ := (L.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))).exists
  have tail : (seqLaw p).real (live R n) < ε / 2 := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hn
    simpa [measureReal_def, ENNReal.toReal_ofReal (half_pos hε).le] using h
  refine ⟨(ε / 2) / ((n : ℝ) + 1), div_pos (half_pos hε) (by positivity), fun q hq ↦ ?_⟩
  have crude : (∑ i ∈ Finset.range n, seqLaw p (live R i)) ≤ n := by
    simpa using (Finset.sum_le_sum (s := Finset.range n) (f := fun i ↦ seqLaw p (live R i))
      (g := fun _ ↦ (1 : ℝ≥0∞)) (fun _ _ ↦ prob_le_one))
  have H : ENNReal.ofReal |response R p - response R q| ≤ seqLaw p (live R n) + edist p q * n :=
    (truncation_modulus R p q n).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left crude zero_le))
  rw [edist_dist, dist_comm p q, Subtype.dist_eq, Real.dist_eq] at H
  have finite : ENNReal.ofReal |(q : ℝ) - (p : ℝ)| * n ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  have bound := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, finite⟩) H
  rw [ENNReal.toReal_add (measure_ne_top _ _) finite, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _),
    ← measureReal_def] at bound
  rw [Subtype.dist_eq, Real.dist_eq, lt_div_iff₀ (by positivity)] at hq
  rw [Real.dist_eq, abs_sub_comm]; linarith [abs_nonneg ((q : ℝ) - (p : ℝ))]

end ProbabilityTheory.CoinCost
