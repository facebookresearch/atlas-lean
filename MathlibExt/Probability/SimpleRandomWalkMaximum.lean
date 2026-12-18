/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.PartialSups
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.HittingTime

/-!
# Finite path counting for the fair simple random walk

`ProbabilityTheory.SimpleRandomWalkMaximum.walkPosition` is the position after finitely many
increments. `ProbabilityTheory.SimpleRandomWalkMaximum.admissiblePaths` describes lattice paths
starting at zero with steps of size `±1`, and
`ProbabilityTheory.SimpleRandomWalkMaximum.positionPath` records all positions through a given time.

## Main results

* `ProbabilityTheory.SimpleRandomWalkMaximum.step_pattern_probability`: each admissible increment
  pattern has probability `2⁻ⁿ` for independent measurable fair `±1` increments.
* `ProbabilityTheory.SimpleRandomWalkMaximum.finite_path_counting`: for independent measurable
  increments taking values `±1` almost surely, each sign with probability `1/2`, the probability
  of an arbitrary set of position paths is its number of admissible paths divided by `2ⁿ`.

* `reflection_bijOn`: reflecting across a positive level after the first visit bijects the
  hitting paths ending below or at that level with paths to the reflected endpoint.
* `reflection_probability`: the joint maximum and endpoint probability, including its
  binomial value and the parity and range restrictions.

## References

Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Simple Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html),
section *The Maximum Position*;
William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I,
third edition, Wiley, 1968, chapter III (Fluctuations in Coin Tossing and Random Walks).
-/

@[expose] public section

namespace ProbabilityTheory.SimpleRandomWalkMaximum

open MeasureTheory

/-- Position after `n` steps, with `X 0` denoting the source's first increment `ξ₁`.
The empty sum gives `S₀ = 0`. -/
def walkPosition {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  ∑ i ∈ Finset.range n, X i ω

/-- The lattice paths of length `n` starting at zero and taking steps of size `±1`. -/
def admissiblePaths (n : ℕ) : Set (Fin (n + 1) → ℤ) :=
  {p | p 0 = 0 ∧ ∀ i : Fin n,
    p i.succ - p i.castSucc = 1 ∨ p i.succ - p i.castSucc = -1}

/-- The position path up to and including time `n`. -/
def positionPath {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : Fin (n + 1) → ℤ :=
  fun k => walkPosition X k ω

/-- For independent fair ±1-valued random variables on a probability space, every admissible
length-`n` increment pattern has probability `2⁻ⁿ`. -/
lemma step_pattern_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ)
    (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2)
    (n : ℕ) (ε : Fin n → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    μ {ω | ∀ i : Fin n, X i ω = ε i} = (1 / 2 : ENNReal) ^ n := by
  have hJoint := iIndepFun.map_fun_eq_pi_map
    (fun i : Fin n => (hMeas i).aemeasurable) (hIndep.precomp Fin.val_injective)
  have hEval : Measurable (fun (ω : Ω) (i : Fin n) => X i ω) := Measurable.of_eval fun i => hMeas i
  have hSet : {ω | ∀ i : Fin n, X i ω = ε i} =
      (fun (ω : Ω) (i : Fin n) => X i ω) ⁻¹' {ε} := by ext ω; simp [funext_iff]
  rw [hSet, ← Measure.map_apply hEval (measurableSet_singleton ε), hJoint,
    Measure.pi_singleton]
  have hMarginal (i : Fin n) : μ.map (X i) {ε i} = 1 / 2 := by
    rw [Measure.map_apply (hMeas i) (measurableSet_singleton _)]
    rcases hε i with h | h <;> simp only [h, Set.preimage_singleton]
    · exact (hFair i).1
    · exact (hFair i).2
  simp [hMarginal]

private theorem path_ext (n : ℕ) (p q : Fin (n + 1) → ℤ) (h0 : p 0 = q 0)
    (hstep : ∀ i : Fin n, p i.succ - p i.castSucc = q i.succ - q i.castSucc) : p = q := by
  funext k
  induction k using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    have hi := hstep i
    omega

private theorem admissiblePaths_finite (n : ℕ) : (admissiblePaths n).Finite := by
  classical
  let f : admissiblePaths n → (Fin n → Bool) :=
    fun p i => decide (p.1 i.succ - p.1 i.castSucc = 1)
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply path_ext n p.1 q.1 (p.2.1.trans q.2.1.symm)
    intro i
    have hi := congrFun h i
    rcases p.2.2 i with hp | hp <;> rcases q.2.2 i with hq | hq <;> simp_all [f]
  have := Finite.of_injective f hf
  exact Set.toFinite _

private theorem positionPath_step {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω)
    (i : Fin n) : positionPath X n ω i.succ - positionPath X n ω i.castSucc = X i ω := by
  simp [positionPath, walkPosition, Finset.sum_range_succ]

private theorem path_fiber {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ)
    (p : Fin (n + 1) → ℤ) (hp : p 0 = 0) :
    {ω | positionPath X n ω = p} =
      ⋂ i : Fin n, {ω | X i ω = p i.succ - p i.castSucc} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · intro h i
    rw [← h, positionPath_step]
  · intro h
    apply path_ext n (positionPath X n ω) p
    · simpa [positionPath, walkPosition] using hp.symm
    · intro i
      rw [positionPath_step, h i]

private theorem path_fiber_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ) (hMeas : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ)
    (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2)
    (n : ℕ) (p : Fin (n + 1) → ℤ) (hp : p ∈ admissiblePaths n) :
    μ {ω | positionPath X n ω = p} = (1 / 2 : ENNReal) ^ n := by
  rw [path_fiber X n p hp.1]
  simpa only [Set.ofPred_forall] using
    step_pattern_probability μ X hMeas hIndep hFair n
      (fun i => p i.succ - p i.castSucc) hp.2

/-- The fair simple random walk starts at zero and has independent measurable increments,
each taking values $\pm 1$ almost surely with probability $1/2$ for either sign.
Every event determined by the positions through time `n` has probability equal to the
number of its admissible paths divided by $2^n$; in particular each individual admissible
path has probability $2^{-n}$. This includes the unique empty path when $n = 0$.

Measurability is stated explicitly, and increments are indexed from zero rather than one.
Null exceptional outcomes are permitted by `hSteps`.

Sources: Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Simple Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html),
section *The Maximum Position*;
William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I,
third edition, Wiley, 1968, chapter III (Fluctuations in Coin Tossing and Random Walks). -/
public theorem finite_path_counting {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ)
    (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hSteps : ∀ i, ∀ᵐ ω ∂μ, X i ω = 1 ∨ X i ω = -1)
    (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2)
    (n : ℕ) (A : Set (Fin (n + 1) → ℤ)) :
    μ {ω | positionPath X n ω ∈ A} =
      ((admissiblePaths n ∩ A).ncard : ENNReal) / (2 : ENNReal) ^ n
    := by
  classical
  have hfinite := (admissiblePaths_finite n).inter_of_left A
  let s := hfinite.toFinset
  have hae : ∀ᵐ ω ∂μ, positionPath X n ω ∈ admissiblePaths n := by
    filter_upwards [ae_all_iff.2 hSteps] with ω hω
    exact ⟨by simp [positionPath, walkPosition], fun i => by
      simpa only [positionPath_step] using hω i⟩
  have hevent : {ω | positionPath X n ω ∈ A} =ᵐ[μ]
      positionPath X n ⁻¹' (↑s : Set (Fin (n + 1) → ℤ)) := by
    filter_upwards [hae] with ω hω
    simp [s, hω]
  have hmeas : Measurable (positionPath X n) := by
    apply Measurable.of_eval
    intro k
    simpa only [positionPath, walkPosition] using
      Finset.measurable_sum (Finset.range k.val) (fun i _ => hMeas i)
  rw [measure_congr hevent, ← sum_measure_preimage_singleton s
    (fun p _ => hmeas (measurableSet_singleton p))]
  have hf (p : Fin (n + 1) → ℤ) (hp : p ∈ s) :
      μ (positionPath X n ⁻¹' {p}) = (1 / 2 : ENNReal) ^ n :=
    path_fiber_measure μ X hMeas hIndep hFair n p ((hfinite.mem_toFinset.1 hp).1)
  rw [Finset.sum_congr rfl hf]
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfinite]
  simp [div_eq_mul_inv, ENNReal.inv_pow]

/-- **Reflection after the first visit.** On an integer path $s$, the position at time $k$ stays
$s_k$ if the path has not yet visited $a$, and is $2a-s_k$ otherwise.

Source: Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
The Simple Random Walk,
[The Maximum Position](https://www.randomservices.org/random/bernoulli/Walk.html#max),
proof of the maximum-position distribution. Siegrist describes reflection on paths that hit the
level; the map here is defined on every finite integer sequence and fixes sequences that never hit
it. -/
def reflectAfterHit {n : ℕ} (a : ℤ) (s : Fin (n + 1) → ℤ) (k : Fin (n + 1)) : ℤ :=
  if ∃ i ≤ k, s i = a then 2 * a - s k else s k

private lemma reflect_eq_level {n : ℕ} (a : ℤ) (s : Fin (n + 1) → ℤ) (k) :
    reflectAfterHit a s k = a ↔ s k = a := by
  unfold reflectAfterHit
  split <;> omega

private lemma reflect_twice {n : ℕ} (a : ℤ) :
    Function.Involutive (reflectAfterHit (n := n) a) := by
  intro s
  funext k
  have h : (∃ i ≤ k, reflectAfterHit a s i = a) ↔ ∃ i ≤ k, s i = a := by
    simp only [reflect_eq_level]
  change (if ∃ i ≤ k, reflectAfterHit a s i = a then _ else _) = _
  rw [if_congr h rfl rfl]
  unfold reflectAfterHit
  split <;> omega

private lemma reflect_admissible {n : ℕ} {a : ℤ} (ha : 0 < a) {s : Fin (n + 1) → ℤ}
    (hs : s ∈ admissiblePaths n) : reflectAfterHit a s ∈ admissiblePaths n := by
  constructor
  · simp [reflectAfterHit, hs.1, ha.ne]
  intro i
  have hd := hs.2 i
  by_cases h : ∃ j ≤ i.castSucc, s j = a
  · have h' : ∃ j ≤ i.succ, s j = a := by
      obtain ⟨j, hj, hja⟩ := h
      exact ⟨j, hj.trans (Fin.castSucc_le_succ i), hja⟩
    simp only [reflectAfterHit, ite_eq_left h, ite_eq_left h']
    omega
  · rw [reflectAfterHit, reflectAfterHit, ite_eq_right h]
    split_ifs with h'
    · obtain ⟨j, hj, hja⟩ := h'
      have hj' : ¬ j ≤ i.castSucc := fun hj' ↦ h ⟨j, hj', hja⟩
      have : j = i.succ := Fin.ext (by
        change j.val = i.val + 1
        change j.val ≤ i.val + 1 at hj
        change ¬ j.val ≤ i.val at hj'
        omega)
      subst j; omega
    · exact hd

-- A nearest-neighbor path cannot cross an integer level without visiting it.
private lemma visit_of_le {n : ℕ} {a : ℤ} (ha : 0 < a) {s : Fin (n + 1) → ℤ}
    (hs : s ∈ admissiblePaths n) (k : Fin (n + 1)) (hk : a ≤ s k) : ∃ j ≤ k, s j = a := by
  induction k using Fin.induction with
  | zero => rw [hs.1] at hk; omega
  | succ i ih =>
    by_cases h : a ≤ s i.castSucc
    · obtain ⟨j, hj, hj'⟩ := ih h
      exact ⟨j, hj.trans (Fin.castSucc_le_succ i), hj'⟩
    · have hd := hs.2 i
      exact ⟨_, le_rfl, by omega⟩

/-- **Discrete reflection principle.** For a positive integer level $a$ and endpoint $b\le a$,
reflection after the first visit to $a$ bijects length-$n$ nearest-neighbor paths from $0$ to $b$
that visit $a$ with all such paths from $0$ to $2a-b$. Reflection is its own inverse.

Source: Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
The Simple Random Walk,
[The Maximum Position](https://www.randomservices.org/random/bernoulli/Walk.html#max),
reflection argument in the proof of the maximum-position distribution. Siegrist uses this
first-hit correspondence for $b\le a\le n$; the self-inverse bijection is made explicit here,
including the empty path families when $a>n$. -/
theorem reflection_bijOn (n : ℕ) {a b : ℤ} (ha : 0 < a) (hb : b ≤ a) :
    let A := admissiblePaths n ∩ {s | (∃ k, s k = a) ∧ s (Fin.last n) = b}
    let B := admissiblePaths n ∩ {s | s (Fin.last n) = 2 * a - b}
    Set.BijOn (reflectAfterHit a) A B ∧ Set.InvOn (reflectAfterHit a) (reflectAfterHit a) A B := by
  intro A B
  have hinv := reflect_twice (n := n) a
  refine ⟨⟨?_, hinv.injective.injOn, ?_⟩, fun _ _ ↦ hinv _, fun _ _ ↦ hinv _⟩
  · rintro s ⟨hs, ⟨k, hk⟩, he⟩
    exact ⟨reflect_admissible ha hs, by
      change reflectAfterHit a s (Fin.last n) = _
      rw [reflectAfterHit, ite_eq_left ⟨k, Fin.le_last _, hk⟩, he]⟩
  · rintro s ⟨hs, he⟩
    change s (Fin.last n) = _ at he
    obtain ⟨j, hj, hj'⟩ := visit_of_le ha hs (Fin.last n) (by omega)
    refine ⟨reflectAfterHit a s, ⟨reflect_admissible ha hs, ⟨j, (reflect_eq_level ..).2 hj'⟩, ?_⟩,
      hinv s⟩
    rw [reflectAfterHit, ite_eq_left ⟨j, hj, hj'⟩, he]; ring

private def fromUps {n : ℕ} (u : Finset (Fin n)) : Fin (n + 1) → ℤ :=
  Fin.partialSum fun i ↦ if i ∈ u then 1 else -1

private lemma fromUps_step {n : ℕ} (u : Finset (Fin n)) (i : Fin n) :
    fromUps u i.succ - fromUps u i.castSucc = if i ∈ u then 1 else -1 := by
  simp [fromUps, Fin.partialSum_succ]

private lemma fromUps_last {n : ℕ} (u : Finset (Fin n)) :
    fromUps u (Fin.last n) = 2 * (u.card : ℤ) - n := by
  have h (i : Fin n) : (if i ∈ u then 1 else -1 : ℤ) = (if i ∈ u then 2 else 0) - 1 := by
    split <;> simp_all
  simp only [fromUps, Fin.partialSum, Fin.val_last]
  rw [List.take_of_length_le (by simp), Fin.sum_ofFn]
  simp only [h, Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp [mul_comm]

private def ups {n : ℕ} (s : Fin (n + 1) → ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ s i.succ - s i.castSucc = 1

private lemma fromUps_ups {n : ℕ} {s : Fin (n + 1) → ℤ} (hs : s ∈ admissiblePaths n) :
    fromUps (ups s) = s := by
  apply path_ext
  · simpa [fromUps] using hs.1.symm
  · intro i
    rw [fromUps_step]
    rcases hs.2 i with h | h <;> simp [ups, h]

private lemma endpoint_count (n : ℕ) {c : ℤ} (hc : 0 ≤ c) :
    (admissiblePaths n ∩ {s | s (Fin.last n) = c}).ncard =
      if (n + c) % 2 = 0 ∧ c ≤ n then n.choose ((n + c) / 2).toNat else 0 := by
  classical
  let A := admissiblePaths n ∩ {s | s (Fin.last n) = c}
  have hcard (s : A) : 2 * ((ups s.val).card : ℤ) - n = c := by
    rw [← fromUps_last, fromUps_ups s.property.1]; exact s.property.2
  by_cases h : (n + c) % 2 = 0 ∧ c ≤ n
  · rw [ite_eq_left h]
    let k := ((n + c) / 2).toNat
    let e : A ≃ {u : Finset (Fin n) // u.card = k} := {
      toFun s := ⟨ups s.val, by have := hcard s; dsimp [k]; omega⟩
      invFun u := ⟨fromUps u, ⟨by simp [fromUps], fun i ↦ by rw [fromUps_step]; split <;> simp⟩, by
        change fromUps _ (Fin.last n) = c
        rw [fromUps_last, u.property]; dsimp [k]; omega⟩
      left_inv s := Subtype.ext (fromUps_ups s.property.1)
      right_inv u := Subtype.ext (Finset.ext fun i ↦ by simp [ups, fromUps_step]) }
    exact (Nat.card_congr e).trans (by simp [Nat.card_eq_fintype_card, Fintype.card_finset_len, k])
  · rw [ite_eq_right h]
    apply Set.ncard_eq_zero_iff.mpr (Or.inl ?_)
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have he : 2 * ((ups s).card : ℤ) - n = c := hcard ⟨s, hs⟩
    have hb := Finset.card_le_univ (ups s)
    simp only [Fintype.card_fin] at hb
    omega

/-- **Joint reflection law for a fair simple walk.** For independent fair $\pm1$ increments,
write $S_k$ for their sum through time $k$, starting at zero, and $M_n=\max_{0\le k\le n}S_k$.
For integers $a>0$ and $b\le a$, $P(M_n\ge a,S_n=b)=P(S_n=2a-b)$. This probability is
$2^{-n}\binom n{(n+2a-b)/2}$ if $n+b$ is even and $2a-b\le n$, and zero otherwise.

Source: Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
The Simple Random Walk,
[The Maximum Position](https://www.randomservices.org/random/bernoulli/Walk.html#max),
proof of the maximum-position distribution, and
[The Simple Symmetric Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html#sym),
endpoint distribution. The displayed reflection identity there assumes $a\le n$; for $a>n$
both probabilities vanish. -/
theorem reflection_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ) (hMeas : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ)
    (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2)
    (n : ℕ) {a b : ℤ} (ha : 0 < a) (hb : b ≤ a) :
    μ {ω | a ≤ partialSups (fun k ↦ walkPosition X k ω) n ∧ walkPosition X n ω = b} =
        μ {ω | walkPosition X n ω = 2 * a - b} ∧
      μ {ω | walkPosition X n ω = 2 * a - b} =
        if (n + b) % 2 = 0 ∧ 2 * a - b ≤ n then
          (n.choose ((n + 2 * a - b) / 2).toNat : ENNReal) / 2 ^ n else 0 := by
  have hSteps (i : ℕ) : ∀ᵐ ω ∂μ, X i ω = 1 ∨ X i ω = -1 := by
    let U := {ω | X i ω = 1}
    let D := {ω | X i ω = -1}
    have hD : MeasurableSet D := (hMeas i) (measurableSet_singleton (-1))
    have hU : MeasurableSet U := (hMeas i) (measurableSet_singleton 1)
    change U ∪ D ∈ ae μ
    rw [mem_ae_iff_prob_eq_one (hU.union hD), measure_union _ hD, (hFair i).1, (hFair i).2]
    · exact ENNReal.add_halves 1
    · exact Set.disjoint_left.mpr fun _ (hu : X i _ = 1) (hd : X i _ = -1) ↦ by omega
  let A := {s : Fin (n + 1) → ℤ | (∃ k, a ≤ s k) ∧ s (Fin.last n) = b}
  let C := {s : Fin (n + 1) → ℤ | s (Fin.last n) = 2 * a - b}
  have hA : admissiblePaths n ∩ A =
      admissiblePaths n ∩ {s | (∃ k, s k = a) ∧ s (Fin.last n) = b} := by
    ext s
    constructor
    · rintro ⟨hs, ⟨k, hk⟩, he⟩
      obtain ⟨j, _, hj⟩ := visit_of_le ha hs k hk
      exact ⟨hs, ⟨j, hj⟩, he⟩
    · rintro ⟨hs, ⟨k, hk⟩, he⟩
      exact ⟨hs, ⟨k, hk.ge⟩, he⟩
  have hev : {ω | a ≤ partialSups (fun k ↦ walkPosition X k ω) n ∧ walkPosition X n ω = b} =
      {ω | positionPath X n ω ∈ A} := by
    ext ω
    refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨j, hj, hmax⟩ := exists_partialSups_eq (fun k ↦ walkPosition X k ω) n
      exact ⟨⟨j, by omega⟩, h.trans hmax.le⟩
    · exact hk.trans (le_partialSups_of_le (fun i ↦ walkPosition X i ω) (Nat.le_of_lt_succ k.isLt))
  have hc := finite_path_counting μ X hMeas hIndep hSteps hFair n C
  constructor
  · rw [hev, finite_path_counting μ X hMeas hIndep hSteps hFair, hA,
      (reflection_bijOn n ha hb).1.ncard_eq]
    exact hc.symm
  · change μ {ω | positionPath X n ω ∈ C} = _
    rw [hc, endpoint_count n (show 0 ≤ 2 * a - b by omega)]
    by_cases h : (n + b) % 2 = 0 ∧ 2 * a - b ≤ n
    · have h' : (↑n + (2 * a - b)) % 2 = 0 ∧ 2 * a - b ≤ n := by omega
      rw [ite_eq_left h', ite_eq_left h, ← add_sub_assoc]
    · have h' : ¬ ((↑n + (2 * a - b)) % 2 = 0 ∧ 2 * a - b ≤ n) := by omega
      rw [ite_eq_right h', ite_eq_right h]; simp

end ProbabilityTheory.SimpleRandomWalkMaximum
