/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith

/-!
# Load and time-window feasibility of a fixed route

The route is already ordered. The first position is depot departure and the last one is depot
return, even if there are no customers. Nonnegative real service and travel times are fixed;
waiting is allowed. Capacity is independent of the schedule. Deliveries alone start with the
whole demand aboard; mixed routes start with a given load and change it at each visit. The load
check does not enforce pickup-before-delivery for paired requests.

## References

* ATLAS, *Load and time-window feasibility of a fixed route*, opening statement (no external
  source).
-/

public section

namespace Domains.OperationsResearch.VehicleRouting

/-- **Load and time-window feasibility of a fixed route.** For $m$ ordered customer visits and
both depot events, suppose every real window $[e_k,l_k]$ has $e_k \le l_k$, each service and travel
time is nonnegative, and departure has zero service time. With waiting allowed, the schedule
obtained by the earliest-start recurrence is pointwise nondecreasing in the chosen departure
time. A schedule meeting all windows and leg times exists exactly when the recurrence started at
$e_0$ meets all upper deadlines through depot return.

For real capacity $Q$, nonnegative delivery-only demands $q$ can be served within capacity
exactly when their sum is at most $Q$, starting with the full sum aboard. With arbitrary signed
load changes, capacity feasibility means that the given initial load plus every prefix sum,
including the empty and full prefixes, lies in $[0,Q]$. For visits $j < i$ and $0 \le q \le Q$,
the initial load $q$ with the changes $+q$ at the pickup visit $i$, $-q$ at the delivery visit $j$
and $0$ at every other visit passes this prefix test, so the load test does not enforce that each
pickup precedes its delivery.

Source: ATLAS, *Load and time-window feasibility of a fixed route*, opening statement. -/
theorem fixed_route_feasibility {m : ℕ} (e l : Fin (m + 2) → ℝ)
    (serviceTimes : {s : Fin (m + 1) → ℝ // s 0 = 0 ∧ ∀ i, 0 ≤ s i})
    (travelTimes : {t : Fin (m + 1) → ℝ // ∀ i, 0 ≤ t i}) (hw : ∀ k, e k ≤ l k) (Q : ℝ) :
    let service := serviceTimes.val
    let travel := travelTimes.val
    let earliest (d : ℝ) : Fin (m + 2) → ℝ :=
      Fin.induction d fun i prev => max (e i.succ) (prev + service i + travel i)
    let timeFeasible := ∃ τ : Fin (m + 2) → ℝ,
      (∀ k, τ k ∈ Set.Icc (e k) (l k)) ∧
      ∀ i : Fin (m + 1), τ i.castSucc + service i + travel i ≤ τ i.succ
    let deadlines := ∀ i : Fin (m + 1), earliest (e 0) i.succ ≤ l i.succ
    let loadFeasible (initial : ℝ) (change : Fin m → ℝ) := ∃ load : Fin (m + 1) → ℝ,
      load 0 = initial ∧ (∀ i : Fin m, load i.succ = load i.castSucc + change i) ∧
      ∀ k, load k ∈ Set.Icc 0 Q
    let prefixes (initial : ℝ) (change : Fin m → ℝ) :=
      ∀ k, initial + Fin.partialSum change k ∈ Set.Icc 0 Q
    Monotone earliest ∧ (timeFeasible ↔ deadlines) ∧
    (∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) →
      (loadFeasible (∑ i, q i) (fun i => -q i) ↔ (∑ i, q i) ≤ Q)) ∧
    (∀ initial change, loadFeasible initial change ↔ prefixes initial change) ∧
    (∀ (i j : Fin m) (q : ℝ), j < i → 0 ≤ q → q ≤ Q →
      prefixes q (Pi.single i q - Pi.single j q)) := by
  intro service travel earliest timeFeasible deadlines loadFeasible prefixes
  have he0 (d : ℝ) : earliest d 0 = d := by simp [earliest]
  have hstep (d : ℝ) (i : Fin (m + 1)) :
      earliest d i.succ = max (e i.succ) (earliest d i.castSucc + service i + travel i) := by
    simp only [earliest, Fin.induction_succ]
  have hmono : Monotone earliest := by
    intro a b hab k
    induction k using Fin.induction with
    | zero => simpa only [he0] using hab
    | succ i ih =>
      rw [hstep, hstep]
      exact max_le_max le_rfl (add_le_add_left (add_le_add_left ih _) _)
  have htime : timeFeasible ↔ deadlines := by
    constructor
    · rintro ⟨τ, hwin, hleg⟩
      have hle (k : Fin (m + 2)) : earliest (e 0) k ≤ τ k := by
        induction k using Fin.induction with
        | zero => simpa only [he0] using (hwin 0).1
        | succ i ih =>
          rw [hstep]
          exact max_le (hwin i.succ).1
            ((add_le_add_left (add_le_add_left ih _) _).trans (hleg i))
      exact fun i => (hle i.succ).trans (hwin i.succ).2
    · intro h
      refine ⟨earliest (e 0), ?_, ?_⟩
      · intro k
        refine Fin.cases ?_ (fun i => ?_) k
        · simpa only [he0, Set.mem_Icc, le_refl, true_and] using hw 0
        · exact ⟨by rw [hstep]; exact le_max_left _ _, h i⟩
      · intro i
        rw [hstep]
        exact le_max_right _ _
  have hload (initial : ℝ) (change : Fin m → ℝ) :
      loadFeasible initial change ↔ prefixes initial change := by
    constructor
    · rintro ⟨load, h0, hstep, hcap⟩ k
      have hdiff (i : Fin m) : -load i.castSucc + load i.succ = change i := by
        rw [hstep i, ← add_assoc, neg_add_cancel, zero_add]
      have htrace : load k = initial + Fin.partialSum change k := by
        simpa [h0, hdiff, vadd_eq_add] using (congrFun (Fin.partialSum_left_neg load) k).symm
      rw [← htrace]
      exact hcap k
    · intro h
      refine ⟨fun k => initial + Fin.partialSum change k, by simp, ?_, h⟩
      intro i
      dsimp only
      rw [Fin.partialSum_succ, add_assoc]
  have hprec (i j : Fin m) (q : ℝ) (hji : j < i) (hq : 0 ≤ q) (hqQ : q ≤ Q) :
      prefixes q (Pi.single i q - Pi.single j q) := by
    have hji' : j.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hji
    rw [← hload]
    refine ⟨fun k => q - (if j.castSucc < k then q else 0) + (if i.castSucc < k then q else 0),
      by simp, fun k => ?_, fun k => ?_⟩
    · simp only [Pi.sub_apply, Pi.single_apply, Fin.castSucc_lt_succ_iff,
        Fin.castSucc_lt_castSucc_iff]
      split_ifs <;> first | (exfalso; omega) | ring1
    · dsimp only
      split_ifs <;> first
        | constructor <;> linarith
        | exact absurd (hji'.trans ‹i.castSucc < k›) ‹¬j.castSucc < k›
  refine ⟨hmono, htime, ?_, hload, hprec⟩
  intro q hq
  rw [hload]
  constructor
  · intro h
    simpa using (h 0).2
  · intro h
    let remaining (k : Fin (m + 1)) := (∑ i, q i) + Fin.partialSum (fun i => -q i) k
    have hanti : Antitone remaining := by
      have hstep' : ∀ i : Fin m, remaining i.succ ≤ remaining i.castSucc := by
        intro i
        dsimp [remaining]
        rw [Fin.partialSum_succ]
        linarith [hq i]
      have hlt {i j : Fin (m + 1)} (hij : i < j) : remaining j ≤ remaining i :=
        (Fin.liftFun_iff_succ (· ≥ ·)).mpr hstep' hij
      intro i j hij
      rcases lt_or_eq_of_le hij with hlt' | rfl
      · exact hlt hlt'
      · rfl
    have hzero : remaining 0 = ∑ i, q i := by simp [remaining]
    have hlast : remaining (Fin.last m) = 0 := by
      have htake : (List.ofFn (fun i => -q i)).take m = List.ofFn (fun i => -q i) :=
        List.take_of_length_le (by simp)
      simp [remaining, Fin.partialSum, htake, Fin.sum_ofFn, Finset.sum_neg_distrib]
    intro k
    have h1 := hanti (Fin.le_last k)
    have h2 := hanti (Fin.zero_le k)
    rw [hlast] at h1
    rw [hzero] at h2
    exact ⟨h1, h2.trans h⟩

end Domains.OperationsResearch.VehicleRouting
