/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.OrbitCertificates
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Topology.Instances.Nat

open Set Filter Function MathlibExt.OrbitCertificates
open scoped Topology

namespace OrbitCertificatesTest

-- With one repeated action this is the ordinary Birkhoff sum plus the terminal charge.
example {X : Type*} (T : X → X) (f a : X → ℝ) (n : ℕ) (x : X) :
    payoff (fun _ : Unit ↦ T) (fun _ ↦ f) a (List.replicate n ()) x =
      birkhoffSum T f n x + a (T^[n] x) := by
  induction n generalizing x with
  | zero => simp [payoff]
  | succ n ih =>
    rw [List.replicate_succ, payoff, ih, birkhoffSum_succ_apply', iterate_succ_apply]; ring

private def switchCost (i x : Bool) : ℝ := if i = x then -1 else 1

-- A reserve of at most one works for each action separately. There is no common reserve,
-- even without an upper cap: switching would require paying one in both directions.
example : (∀ i : Bool, ∃ v : Bool → ℝ, (∀ x, v x ∈ Icc 0 1) ∧
    ∀ x, switchCost i x + v i ≤ v x) ∧
    ¬ (∃ v : Bool → ℝ, ∀ i x, switchCost i x + v i ≤ v x) := by
  constructor
  · intro i; refine ⟨fun x ↦ if i = x then 0 else 1, ?_, ?_⟩
    · intro x; cases i <;> cases x <;> norm_num
    · intro x; cases i <;> cases x <;> norm_num [switchCost]
  · rintro ⟨v, hv⟩; have h := hv true false; have k := hv false true
    norm_num [switchCost] at h k; linarith

-- The reverse direction of the cap test detects the violating two-action word explicitly.
example : ¬ IsLeast {v : Bool → ℝ | (fun _ ↦ 0) ≤ v ∧ v ≤ (fun _ ↦ 1) ∧
      ∀ i x, switchCost i x + v i ≤ v x}
    (fun x ↦ ⨆ w, payoff (fun i _ ↦ i) switchCost (fun _ ↦ 0) w x) := by
  intro H
  have bad := (capped_iff (fun (i : Bool) _ ↦ i) switchCost (fun _ ↦ 0) (fun _ ↦ 1)).mpr H
    false [true, false]
  norm_num [payoff, switchCost] at bad

private def next (_ _ : Bool) := true
private def cost (i x : Bool) : ℝ := if x then -5 else if i then 4 else 2
private def stop (x : Bool) : ℝ := if x then 2 else 1
private def budget (x : Bool) : ℝ := if x then 2 else 6

private lemma block (x : Bool) (w : List Bool) (h : w.length = 1 + 1) :
    payoff next cost stop w x ≤ stop x := by
  obtain ⟨i, j, rfl⟩ : ∃ i j, w = [i, j] := by
    cases w with
    | nil => simp at h
    | cons i w => cases w with
      | nil => simp at h
      | cons j w =>
        have hh : w.length + 1 + 1 = 1 + 1 := h
        have hw : w.length = 0 := by omega
        exact ⟨i, j, by rw [List.length_eq_zero_iff.mp hw]⟩
  cases x <;> cases i <;> cases j <;> norm_num [payoff,cost,stop,next]

-- All length-two words are dominated by stopping, but taking one step is uniquely best at
-- the false start. The two least reserves are six and two, not the two stopping costs.
example : horizon next cost stop 1 = budget ∧
    ∀ x, ∃ w : List Bool, w.length ≤ 1 ∧ IsGreatest (range fun z ↦ payoff next cost stop z x)
      (payoff next cost stop w x) := by
  obtain ⟨_, least, short⟩ := finite_block (T := next) (c := cost)
    (fun _ ↦ continuous_of_discreteTopology) (fun _ ↦ continuous_of_discreteTopology)
    (show Continuous stop from continuous_of_discreteTopology) 1 block
  have feasible : stop ≤ budget ∧ ∀ i x, cost i x + budget (next i x) ≤ budget x := by
    constructor
    · intro x; cases x <;> norm_num [stop,budget]
    · intro i x; cases i <;> cases x <;> norm_num [cost,budget,next]
  refine ⟨le_antisymm (least.2 feasible) ?_, short⟩
  intro x; cases x with
  | true => exact least.1.1 true
  | false => have pay := least.1.2 true false; have atTrue := least.1.1 true
             change 4 + horizon next cost stop 1 true ≤ horizon next cost stop 1 false at pay
             change 2 ≤ horizon next cost stop 1 true at atTrue
             change 6 ≤ horizon next cost stop 1 false; linarith

-- The cap is finite at each state but unbounded over the state space.
example : IsLeast {v : ℕ → ℝ | (fun x : ℕ ↦ (x : ℝ)) ≤ v ∧ v ≤ (fun x : ℕ ↦ (x : ℝ)) ∧
      ∀ _i : Unit, ∀ x, (0 : ℝ) + v x ≤ v x}
    (fun x ↦ ⨆ w : List Unit, payoff (fun _ ↦ id) (fun _ _ ↦ 0) (fun x : ℕ ↦ (x : ℝ)) w x) := by
  apply (capped_iff (fun _ : Unit ↦ id) (fun _ _ ↦ 0) (fun x : ℕ ↦ (x : ℝ)) _).mp
  intro x w; induction w with
  | nil => exact le_rfl
  | cons i w ih => simpa only [payoff, id_eq, zero_add] using ih

private def tick {X : Type*} (_ : Unit) (s : ℕ × X) := (s.1 + 1, s.2)

private lemma tick_cost {X : Type*} (u : ℕ → X → ℝ) (w : List Unit) (j : ℕ) (x : X) :
    payoff tick (fun _ _ ↦ 0) (fun s ↦ -u s.1 s.2) w (j,x) = -u (j+w.length) x := by
  induction w generalizing j with
  | nil => simp [payoff]
  | cons i w ih =>
    simpa [payoff, tick, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih (j + 1)

-- Illustrate Lebl, Basic Analysis I, v6.3, §6.2, Exercise 6.2.10, p. 244: decreasing
-- continuous nonnegative functions on a closed interval with pointwise limit zero converge
-- uniformly. From state (0,x), stopping after n ticks realizes the negative of the nth term.
example {a b : ℝ} (u : ℕ → Icc a b → ℝ) (hc : ∀ n, Continuous (u n)) (hm : Antitone u)
    (hl : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 0)) :
    TendstoUniformly u (fun _ ↦ 0) atTop ∧ ∀ n x,
      horizon tick (fun _ _ ↦ 0) (fun s ↦ -u s.1 s.2) n (0,x) = -u n x := by
  refine ⟨Antitone.tendstoUniformly_of_forall_tendsto hc hm continuous_const hl, ?_⟩
  intro n x; apply IsGreatest.csSup_eq
  constructor
  · exact ⟨List.replicate n (), by simp,
      by simp only [tick_cost, List.length_replicate, Nat.zero_add]⟩
  · rintro _ ⟨w, hw, rfl⟩
    change payoff tick _ _ w (0, x) ≤ -u n x
    rw [tick_cost, Nat.zero_add]; exact neg_le_neg (hm hw x)

-- With a real cap available, the continuous value of the two-state problem gives uniform
-- finite-horizon convergence (and conversely uniform convergence certifies its continuity).
example : TendstoUniformly (horizon next cost stop)
    (fun x ↦ ⨆ w, payoff next cost stop w x) atTop := by
  apply (uniform_horizons_iff (T := next) (c := cost) (a := stop)
    (fun _ ↦ continuous_of_discreteTopology) (fun _ ↦ continuous_of_discreteTopology)
    continuous_of_discreteTopology ?_).mpr continuous_of_discreteTopology
  intro x; refine ⟨budget x, ?_⟩; rintro _ ⟨w,rfl⟩
  induction w generalizing x with
  | nil => cases x <;> norm_num [payoff, stop, budget]
  | cons i w ih => have h := ih true
                   cases x <;> cases i <;> norm_num [payoff, next, cost, budget] at h ⊢ <;> linarith

private def drop (_ : Unit) (s : ℕ → Bool) (k : ℕ) := s (k + 1)
private def reward (s : ℕ → Bool) : ℝ := if s 0 then 1 else 0

private lemma shifted_reward (w : List Unit) (s : ℕ → Bool) :
    payoff drop (fun _ _ ↦ 0) reward w s = if s w.length then 1 else 0 := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    rw [payoff, zero_add, ih]; rfl

-- On the compact binary shift, the option to stop at the first true bit makes the full
-- reserve discontinuous at the all-false sequence. Boundedness of all word costs, even by
-- one common constant, is not enough for uniform convergence.
example : ¬ TendstoUniformly (horizon drop (fun _ _ ↦ 0) reward)
    (fun s ↦ ⨆ w, payoff drop (fun _ _ ↦ 0) reward w s) atTop := by
  let V (s : ℕ → Bool) := ⨆ w, payoff drop (fun _ _ ↦ 0) reward w s
  have bd (s : ℕ → Bool) : BddAbove (Set.range fun w ↦ payoff drop (fun _ _ ↦ 0) reward w s) := by
    refine ⟨1, ?_⟩; rintro _ ⟨w, rfl⟩
    change payoff drop (fun _ _ ↦ 0) reward w s ≤ 1
    rw [shifted_reward]; split <;> norm_num
  intro H
  have cont : Continuous V := (uniform_horizons_iff
    (fun _ ↦ continuous_pi fun k ↦ continuous_apply (k + 1))
    (fun _ ↦ continuous_const) (show Continuous reward from
      (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (continuous_apply 0)) bd).mp H
  let spike (n k : ℕ) := decide (k = n)
  let z := fun _ : ℕ ↦ false
  have lim : Tendsto spike atTop (𝓝 z) := tendsto_pi_nhds.mpr fun k ↦ EventuallyEq.tendsto <|
    (eventually_gt_atTop k).mono fun n hn ↦ by simp [spike, z, hn.ne]
  have zval : V z = 0 := by simp [V, shifted_reward, z, ciSup_const]
  have spikes (n : ℕ) : V (spike n) = 1 := by
    apply le_antisymm
    · apply ciSup_le; intro w; rw [shifted_reward]; split <;> norm_num
    · have h := le_ciSup (bd (spike n)) (List.replicate n ())
      change 1 ≤ ⨆ w, payoff drop (fun _ _ ↦ 0) reward w (spike n)
      calc 1 = payoff drop (fun _ _ ↦ 0) reward (List.replicate n ()) (spike n) := by
             simp [shifted_reward, spike]
           _ ≤ _ := h
  have vanishes := (cont.tendsto z).comp lim
  change Tendsto (fun n ↦ V (spike n)) atTop (𝓝 (V z)) at vanishes
  simp only [spikes, zval] at vanishes
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds vanishes)

end OrbitCertificatesTest
