/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.InteractingTrajectories.Poisson
public import Domains.Biology.PopulationGenetics.InteractingTrajectories.Slopes
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import all Domains.Biology.PopulationGenetics.InteractingTrajectories.Algorithm
import all Domains.Biology.PopulationGenetics.InteractingTrajectories.Kinks
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness and declared cost of the slope walks

This module proves `allSlopes_time_correct`, the correctness and declared
`O((k + 1)(n + 1))` cost of the slope walks for ordered non-degenerate inputs with integer
initial slopes in `{1, …, k}`. The kink bound is from Friedl, Nemkin and Tóbiás,
*Resident fitness computation in linear time and other algorithmic aspects of interacting
trajectories*, Corollary 3.4, https://doi.org/10.1002/rsa.70087.
-/

@[expose] public section

namespace WantedExt.Biology.PoissonianInteractingTrajectoriesWanted

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories
open Cslib.Algorithms.Lean TimeM
open scoped NNReal ENNReal

open private residencyLoop_inv loopInv_init array_toList_getD foldl_of_gt birth_nonneg
  from Domains.Biology.PopulationGenetics.InteractingTrajectories.Algorithm
open private b_sub_envSlope_birth alive_of_height_pos height_pos_of_slope_neg slope_eq_of_alive
  slope_eq_zero_of_not_alive from Domains.Biology.PopulationGenetics.InteractingTrajectories.Kinks

variable {n : ℕ} {t a : ℕ → ℝ}

private noncomputable def relativeHeight (n : ℕ) (t a : ℕ → ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  (line t a i).eval s - env (line t a) n s + 1

private theorem height_of_born (ht : IsOrderedInput n t a) {i : ℕ} (hi : i ≤ n) {s : ℝ}
    (hs : birth t i ≤ s) : height n t a i s = max 0 (relativeHeight n t a i s) := by
  rw [height_eq_clHeight ht hi ((birth_nonneg ht hi).trans hs), clHeight,
    ite_eq_right (not_lt.mpr hs)]
  rfl

private theorem relativeHeight_zero_index (ht : IsOrderedInput n t a) :
    relativeHeight n t a 0 (birth t 0) = 1 := by
  unfold relativeHeight
  rw [env_eq_of_le ht (k := 0) (Nat.zero_le _) le_rfl (fun h => by
    simpa [birth] using ht.1 (Nat.succ_le_of_lt h)), env_zero]
  ring

private theorem alive_at_birth (ht : IsOrderedInput n t a) {i : ℕ} (hi : i ≤ n) :
    (state n t a (stateIndex n t a (birth t i))).Alive i := by
  let s := birth t i
  let S := state n t a (stateIndex n t a s)
  have hS : Inv (t := t) (a := a) n S := inv_state ht _
  obtain ⟨hle, hgt⟩ := state_spec (n := n) (t := t) (a := a) (birth_nonneg ht hi)
  change S.time ≤ s at hle
  change ∀ c ∈ candidates n t S, s < c at hgt
  have hborn : i ≤ S.born := by
    by_contra! hb
    have hc := hgt _ (mem_candidates.2 (Or.inl ⟨show S.born < n by omega, rfl⟩))
    have hti : t i = s := by simp [s, birth, show i ≠ 0 by omega]
    have hbt : t (S.born + 1) ≤ t i := by
      rcases (show S.born + 1 ≤ i by omega).lt_or_eq with h | h
      · exact (ht.2.1 _ _ (by omega) h hi).le
      · rw [h]
    exact (not_lt.mpr (max_le hle (hbt.trans_eq hti))) hc
  refine ⟨hborn, fun hd => ?_⟩
  obtain ⟨j, hj, hdom⟩ := hS.dead_dom i hd
  have hjs := eval_le_env (line t a) (hj.trans hS.born_le) s
  have hdoms := hdom s hle
  have hq : 0 ≤ relativeHeight n t a i s := quantity_birth_nonneg ht hi
  change 0 ≤ (line t a i).eval s - env (line t a) n s + 1 at hq
  have hjt : j ∈ tops (line t a) n s := mem_tops.2 ⟨hj.trans hS.born_le, by linarith⟩
  by_cases hi0 : i = 0
  · subst i
    have h0 := relativeHeight_zero_index ht
    unfold relativeHeight at h0
    change (line t a 0).eval s - env (line t a) n s + 1 = 1 at h0
    linarith
  · have hb := b_sub_envSlope_birth ht hi
    rw [ite_eq_right hi0] at hb
    change (line t a i).b - envSlope (line t a) n s = a i at hb
    have hd' := hdom (s + 1) (by linarith)
    have hdiff := Line.eval_sub_eval (line t a i) (line t a j) s (s + 1)
    linarith [ht.2.2 i (by omega) hi, le_envSlope hjt]

private theorem slope_before_birth (ht : IsOrderedInput n t a) {i : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hb : s < birth t i) : slope n t a i s = 0 := by
  apply slope_eq_zero_of_not_alive ht
  intro hal
  have hi0 : i ≠ 0 := by rintro rfl; simp [birth, not_lt.mpr hs] at hb
  rw [birth, ite_eq_right hi0] at hb
  exact (not_lt.mpr (((inv_state ht _).born_time i (by omega) hal.1).trans (state_spec hs).1)) hb

private theorem slope_of_active (ht : IsOrderedInput n t a) {i : ℕ} (hi : i ≤ n) {s : ℝ}
    (hb : birth t i ≤ s) (h : s = birth t i ∨ 0 < relativeHeight n t a i s) :
    slope n t a i s = (line t a i).b - envSlope (line t a) n s := by
  apply slope_eq_of_alive ht ((birth_nonneg ht hi).trans hb)
  rcases h with rfl | h
  · exact alive_at_birth ht hi
  · apply alive_of_height_pos ht
    rwa [height_of_born ht hi hb, max_eq_right h.le]

private theorem slope_after_extinction (ht : IsOrderedInput n t a) {i : ℕ} (hi : i ≤ n) {s : ℝ}
    (hb : birth t i < s) (h : relativeHeight n t a i s ≤ 0) : slope n t a i s = 0 := by
  apply slope_eq_zero_of_not_alive ht
  intro hal
  have hs := (birth_nonneg ht hi).trans hb.le
  have hheight : height n t a i s = 0 := by
    rw [height_of_born ht hi hb.le, max_eq_left h]
  have hvs : 0 ≤ slope n t a i s := by
    by_contra! hneg
    have := height_pos_of_slope_neg ht hs hal hneg
    linarith
  let S := state n t a (stateIndex n t a s)
  have hI : Inv (t := t) (a := a) n S := inv_state ht _
  have hle : S.time ≤ s := (state_spec hs).1
  change 0 ≤ S.slope i at hvs
  change S.height i + S.slope i * (s - S.time) = 0 at hheight
  rcases hI.alive_pos i hal with hp | ⟨hz, hv⟩
  · nlinarith [mul_nonneg hvs (sub_nonneg.2 hle)]
  · have heq : s = S.time := by
      by_contra hne
      have := mul_pos hv (sub_pos.2 (lt_of_le_of_ne hle (Ne.symm hne)))
      linarith
    obtain ⟨-, hpos, ht'⟩ := hI.alive_zero i hal hz
    rw [birth, ite_eq_right (show i ≠ 0 by omega), ht', ← heq] at hb
    exact (lt_irrefl s) hb

private theorem top_at_zero (ht : IsOrderedInput n t a) {i : ℕ}
    (h : i ∈ tops (line t a) n 0) : i = 0 := by
  rcases birth_le_of_mem_tops ht h with hb | h0
  · exact False.elim ((not_lt.mpr (birth_nonneg ht (mem_tops.1 h).1)) hb)
  · exact h0

private theorem no_three_tops (ht : IsOrderedInput n t a) (hnd : ¬IsDegenerate n t a)
    {s : ℝ} (hs : 0 < s) {i j k : ℕ} (hi : i ∈ tops (line t a) n s)
    (hj : j ∈ tops (line t a) n s) (hk : k ∈ tops (line t a) n s)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : False := by
  have hh : ∀ m ∈ tops (line t a) n s, height n t a m s = 1 := fun m hm =>
    (Finset.mem_filter.mp (show m ∈ atOne n t a s by rwa [atOne_eq_tops ht hs.le])).2
  exact hnd (Or.inl ⟨s, hs, i, j, k, (mem_tops.1 hi).1, (mem_tops.1 hj).1, (mem_tops.1 hk).1,
    hij, hjk, hik, hh i hi, hh j hj, hh k hk⟩)

-- On each interval the resident gives the envelope's value through the right endpoint,
-- and gives its right slope strictly before that endpoint.
private inductive Schedule (n : ℕ) (t a : ℕ → ℝ) : ℝ → ℕ → List (ℝ × ℕ) → Prop
  | last {u m} (index : m ≤ n)
      (on : ∀ s, u ≤ s → env (line t a) n s = (line t a m).eval s ∧
        envSlope (line t a) n s = (line t a m).b) : Schedule n t a u m []
  | cons {u m e rest} (index : m ≤ n) (next : u < e.1)
      (on : ∀ s, u ≤ s → s < e.1 → env (line t a) n s = (line t a m).eval s ∧
        envSlope (line t a) n s = (line t a m).b)
      (endpoint : env (line t a) n e.1 = (line t a m).eval e.1)
      (change : IsResidentChangeTime n t a e.1)
      (tail : Schedule n t a e.1 e.2 rest) : Schedule n t a u m (e :: rest)

private theorem envelope_endpoint {m : ℕ} (hm : m ≤ n) {u e : ℝ} (hlt : u < e)
    (hon : ∀ s, u ≤ s → s < e → env (line t a) n s = (line t a m).eval s) :
    env (line t a) n e = (line t a m).eval e := by
  refine le_antisymm (env_le_of_forall _ fun j hj => ?_) (eval_le_env _ hm e)
  have hcont (i : ℕ) : Continuous ((line t a i).eval) := by unfold Line.eval; fun_prop
  have hnear : ∀ᶠ s in 𝓝[<] e, (line t a j).eval s ≤ (line t a m).eval s := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
    rw [← hon x hx.1.le hx.2]
    exact eval_le_env _ hj x
  exact le_of_tendsto_of_tendsto (hcont j).continuousAt.continuousWithinAt
    (hcont m).continuousAt.continuousWithinAt hnear

private theorem schedule_of_lookup (ht : IsOrderedInput n t a) (hnd : ¬IsDegenerate n t a)
    {cur : ℝ × ℕ} {rest : List (ℝ × ℕ)} (h0 : 0 ≤ cur.1)
    (hprev : cur.1 = 0 ∨ ∃ j ∈ tops (line t a) n cur.1, (line t a j).b < (line t a cur.2).b)
    (htop : ∀ e ∈ cur :: rest, e.2 ∈ tops (line t a) n e.1)
    (hsorted : (cur :: rest).Pairwise fun e f => e.1 ≤ f.1)
    (hsteep : (cur :: rest).Pairwise fun e f => (line t a e.2).b < (line t a f.2).b)
    (hlookup : ∀ s, cur.1 ≤ s →
      rest.foldl (fun j e => if e.1 ≤ s then e.2 else j) cur.2 = topIndex (line t a) n s) :
    Schedule n t a cur.1 cur.2 rest := by
  have hc := htop cur List.mem_cons_self
  have hm := (mem_tops.1 hc).1
  cases rest with
  | nil =>
    refine .last hm fun s hs => ?_
    have he := hlookup s hs
    change cur.2 = topIndex (line t a) n s at he
    rw [he]
    exact ⟨(mem_tops.1 (topIndex_mem _ _ _).1).2.symm, (topIndex_mem _ _ _).2.symm⟩
  | cons e es =>
    have he := htop e (by simp)
    have hle := (List.pairwise_cons.1 hsorted).1 e List.mem_cons_self
    have hb := (List.pairwise_cons.1 hsteep).1 e List.mem_cons_self
    have hlt : cur.1 < e.1 := by
      refine lt_of_le_of_ne hle fun h => ?_
      rw [← h] at he
      rcases hprev with hz | ⟨j, hj, hjb⟩
      · rw [hz] at hc he
        rw [top_at_zero ht hc, top_at_zero ht he] at hb
        exact (lt_irrefl _) hb
      · refine no_three_tops ht hnd (lt_of_le_of_ne h0 (Ne.symm ?_)) hj hc he
          (fun h => by simp [h] at hjb) (fun h => by simp [h] at hb)
          (fun h => by simpa [h] using hjb.trans hb)
        intro hz
        rw [hz] at hj hc
        rw [top_at_zero ht hj, top_at_zero ht hc] at hjb
        exact (lt_irrefl _) hjb
    have hon : ∀ s, cur.1 ≤ s → s < e.1 →
        env (line t a) n s = (line t a cur.2).eval s ∧
        envSlope (line t a) n s = (line t a cur.2).b := by
      intro s hs hse
      have h := hlookup s hs
      rw [foldl_of_gt _ _ _ (fun f hf => ?_)] at h
      · rw [h]
        exact ⟨(mem_tops.1 (topIndex_mem _ _ _).1).2.symm, (topIndex_mem _ _ _).2.symm⟩
      · rcases List.mem_cons.1 hf with rfl | hf
        · exact hse
        · exact hse.trans_le ((List.pairwise_cons.1 (List.pairwise_cons.1 hsorted).2).1 f hf)
    have hend := envelope_endpoint hm hlt (fun s hs hse => (hon s hs hse).1)
    have hct : cur.2 ∈ tops (line t a) n e.1 := mem_tops.2 ⟨hm, hend.symm⟩
    have hchange : IsResidentChangeTime n t a e.1 :=
      ((continuedLines_representation ht).2.1 _).2
        ⟨h0.trans_lt hlt, (envLeftSlope_le hct).trans_lt (hb.trans_le (le_envSlope he))⟩
    refine .cons hm hlt hon hend hchange (schedule_of_lookup ht hnd (h0.trans hle)
      (Or.inr ⟨cur.2, hct, hb⟩) (fun f hf => htop f (List.mem_cons_of_mem _ hf))
      (List.pairwise_cons.1 hsorted).2 (List.pairwise_cons.1 hsteep).2 fun s hs => ?_)
    simpa only [List.foldl_cons, ite_eq_left hs] using hlookup s (hle.trans hs)
termination_by rest.length

private theorem advance_spec {u τ : ℝ} {m : ℕ} {rest : List (ℝ × ℕ)}
    (h : Schedule n t a u m rest) (hτ : u ≤ τ) :
    let p := advanceResidency τ (u, m) rest
    p.time + p.ret.2.length = rest.length ∧
      p.ret.1.1 ≤ τ ∧
      Schedule n t a p.ret.1.1 p.ret.1.2 p.ret.2 ∧
      Schedule n t a τ p.ret.1.2 p.ret.2 := by
  induction h with
  | last hm hon =>
    simp only [advanceResidency, time_pure, ret_pure, List.length_nil, Nat.zero_add]
    exact ⟨True.intro, hτ, .last hm hon, .last hm fun s hs => hon s (hτ.trans hs)⟩
  | @cons u m e rest hm hne hon hE hchange htail ih =>
    rw [advanceResidency]
    split_ifs with he
    · rcases ih he with ⟨hc, hle, ho, htr⟩
      simp only [time_bind, time_tick, ret_bind, List.length_cons]
      refine ⟨?_, hle, ho, htr⟩
      rw [Nat.add_assoc, hc, Nat.add_comm]
    · simp only [time_pure, ret_pure, Nat.zero_add]
      exact ⟨True.intro, hτ, .cons hm hne hon hE hchange htail,
        .cons hm (lt_of_not_ge he) (fun s hs => hon s (hτ.trans hs)) hE hchange htail⟩

private noncomputable def readSlopes (s : ℝ) (w : List (ℝ × ℝ)) (v : ℝ) : ℝ :=
  w.foldl (fun v e => if e.1 ≤ s then e.2 else v) v

private structure WalkSpec (n : ℕ) (t a : ℕ → ℝ) (i : ℕ) (u : ℝ)
    (w : TimeM ℕ (List (ℝ × ℝ))) : Prop where
  before : ∀ s < u, ∀ v, readSlopes s w.ret v = v
  correct : ∀ s, u ≤ s → ∀ z, readSlopes s w.ret z = slope n t a i s
  visits : ∃ F : Finset ℝ, w.time = 1 + F.card ∧
    ∀ r ∈ F, u < r ∧ IsResidentChangeTime n t a r ∧ 0 < height n t a i r

private theorem relativeHeight_affine {i m : ℕ} {u s v : ℝ}
    (hu : env (line t a) n u = (line t a m).eval u)
    (hs : env (line t a) n s = (line t a m).eval s)
    (hv : v = (line t a i).b - (line t a m).b) :
    relativeHeight n t a i s = relativeHeight n t a i u + v * (s - u) := by
  unfold relativeHeight
  rw [hu, hs, hv]
  linarith [Line.eval_sub_eval (line t a i) (line t a m) u s]

private theorem affine_death {q u s v : ℝ} (hv : v < 0) :
    q + v * (s - u) = (-v) * ((u + q / -v) - s) := by
  have h := div_mul_cancel₀ q (neg_ne_zero.2 hv.ne)
  linarith [show (-v) * ((u + q / -v) - s) =
    q / -v * -v + v * (s - u) by ring]

private theorem start_of_walk (ht : IsOrderedInput n t a) {i : ℕ} (hi : i ≤ n) {u v : ℝ}
    (h : u = birth t i ∨ 0 < relativeHeight n t a i u)
    (hv : v = (line t a i).b - envSlope (line t a) n u) :
    0 ≤ relativeHeight n t a i u ∧ (0 < relativeHeight n t a i u ∨ 0 < v) := by
  rcases h with rfl | h
  · refine ⟨quantity_birth_nonneg ht hi, ?_⟩
    by_cases h0 : i = 0
    · subst i
      exact Or.inl (by rw [relativeHeight_zero_index ht]; norm_num)
    · rw [hv, b_sub_envSlope_birth ht hi, ite_eq_right h0]
      exact Or.inr (ht.2.2 i (by omega) hi)
  · exact ⟨h.le, Or.inl h⟩

private theorem positive_on_piece {q u s v : ℝ} (hus : u < s)
    (hq : 0 ≤ q) (hstart : 0 < q ∨ 0 < v)
    (hbefore : v < 0 → s < u + q / -v) : 0 < q + v * (s - u) := by
  by_cases h : v < 0
  · rw [affine_death h]
    exact mul_pos (neg_pos.2 h) (sub_pos.2 (hbefore h))
  · rcases hstart with hq' | hv
    · exact add_pos_of_pos_of_nonneg hq' (mul_nonneg (le_of_not_gt h) (sub_nonneg.2 hus.le))
    · exact add_pos_of_nonneg_of_pos hq (mul_pos hv (sub_pos.2 hus))

private theorem slope_on_piece (ht : IsOrderedInput n t a) {i : ℕ} (hi : i ≤ n)
    {u s v : ℝ} (hbirth : birth t i ≤ u) (hus : u ≤ s)
    (hactive : u = birth t i ∨ 0 < relativeHeight n t a i u)
    (hstart : 0 ≤ relativeHeight n t a i u ∧ (0 < relativeHeight n t a i u ∨ 0 < v))
    (hq : relativeHeight n t a i s = relativeHeight n t a i u + v * (s - u))
    (hv : v = (line t a i).b - envSlope (line t a) n s)
    (hbefore : v < 0 → s < u + relativeHeight n t a i u / -v) :
    slope n t a i s = v := by
  rw [hv]
  refine slope_of_active ht hi (hbirth.trans hus) ?_
  rcases hus.lt_or_eq with hlt | rfl
  · exact Or.inr (hq ▸ positive_on_piece hlt hstart.1 hstart.2 hbefore)
  · exact hactive

private theorem death_after_start {q u v : ℝ}
    (hstart : 0 < q ∨ 0 < v) (hv : v < 0) : u < u + q / -v := by
  have hq := hstart.resolve_right (not_lt.mpr hv.le)
  linarith [div_pos hq (neg_pos.2 hv)]

private theorem no_extinction_at_change (ht : IsOrderedInput n t a) (hnd : ¬IsDegenerate n t a)
    {i : ℕ} (hi : i ≤ n) {u d : ℝ} (hb : birth t i ≤ u) (hud : u < d)
    (hchange : IsResidentChangeTime n t a d) (hzero : relativeHeight n t a i d = 0)
    (hpos : ∀ x, u < x → x < d → 0 < relativeHeight n t a i x) : False := by
  apply hnd
  refine Or.inr (Or.inl ⟨i, hi, d, ⟨hb.trans_lt hud, ?_, ?_⟩, Or.inl hchange⟩)
  · simp [height_of_born ht hi (hb.trans hud.le), hzero]
  · intro x hx
    let y := (max u x + d) / 2
    have hy : max u x < y ∧ y < d := by
      have := max_lt hud hx.2
      dsimp [y]
      constructor <;> linarith
    have hq : 0 < relativeHeight n t a i x :=
      quantity_pos_between (n := n) i (quantity_birth_nonneg ht hi)
        (hpos y ((le_max_left _ _).trans_lt hy.1) hy.2) hx.1 ((le_max_right _ _).trans hy.1.le)
    have hh := height_of_born ht hi hx.1.le
    rw [hh, max_eq_right hq.le]
    exact hq.ne'

private theorem stop_walk (ht : IsOrderedInput n t a) {i : ℕ} (hi : i ≤ n) {u v d : ℝ}
    (hb : birth t i ≤ u) (hud : u < d) (hzero : relativeHeight n t a i d = 0)
    (hon : ∀ s, u ≤ s → s < d → slope n t a i s = v) :
    (∀ s < u, ∀ z, readSlopes s [(u, v), (d, 0)] z = z) ∧
      (∀ s, u ≤ s → ∀ z, readSlopes s [(u, v), (d, 0)] z = slope n t a i s) := by
  refine ⟨fun s hs z => ?_, fun s hs z => ?_⟩
  · simp [readSlopes, not_le.mpr hs, not_le.mpr (hs.trans hud)]
  · by_cases hds : d ≤ s
    · have hq := quantity_nonpos (n := n) i (quantity_birth_nonneg ht hi)
        (hb.trans_lt hud) hds hzero.le
      simp [readSlopes, hs, hds, slope_after_extinction ht hi ((hb.trans_lt hud).trans_le hds) hq]
    · simp [readSlopes, hs, hds, hon s hs (lt_of_not_ge hds)]

private theorem walk_spec (ht : IsOrderedInput n t a) (hnd : ¬IsDegenerate n t a)
    {i : ℕ} (hi : i ≤ n) (HL : Array HalfLine) (L : HalfLine)
    (hHL : ∀ j ≤ n, (HL.getD j default).toLine = line t a j) (hL : L.toLine = line t a i)
    {u : ℝ} {m : ℕ} {rest : List (ℝ × ℕ)} (hsched : Schedule n t a u m rest)
    (hb : birth t i ≤ u) (hactive : u = birth t i ∨ 0 < relativeHeight n t a i u) :
    WalkSpec n t a i u (walkSlopes HL L u m rest) := by
  classical
  have hm : m ≤ n := by cases hsched <;> assumption
  let P := HL.getD m default
  let v := L.slope - P.slope
  let q := relativeHeight n t a i u
  let d := u + q / -v
  have hP : P.toLine = line t a m := hHL m hm
  have hv : v = (line t a i).b - (line t a m).b := by
    change L.toLine.b - P.toLine.b = _
    rw [hL, hP]
  have hdata (hu : env (line t a) n u = (line t a m).eval u) :
      L.toLine.eval u - P.toLine.eval u + 1 = q := by
    rw [hL, hP, show q = relativeHeight n t a i u from rfl, relativeHeight, hu]
  have hlocal (hu : env (line t a) n u = (line t a m).eval u ∧
        envSlope (line t a) n u = (line t a m).b) :
      0 ≤ q ∧ (0 < q ∨ 0 < v) := start_of_walk ht hi hactive (by rw [hv, hu.2])
  have hread (hu : env (line t a) n u = (line t a m).eval u ∧
        envSlope (line t a) n u = (line t a m).b) {s : ℝ} (hs : u ≤ s)
      (hon : env (line t a) n s = (line t a m).eval s ∧
        envSlope (line t a) n s = (line t a m).b) (hbefore : v < 0 → s < d) :
      slope n t a i s = v :=
    slope_on_piece ht hi hb hs hactive (hlocal hu)
      (relativeHeight_affine hu.1 hon.1 hv) (by rw [hv, hon.2]) hbefore
  have hroot (hu : env (line t a) n u = (line t a m).eval u)
      (hd : env (line t a) n d = (line t a m).eval d) (hneg : v < 0) :
      relativeHeight n t a i d = 0 := by
    rw [relativeHeight_affine hu hd hv, affine_death hneg]
    change (-v) * (d - d) = 0
    simp
  cases hsched with
  | last _ hon =>
    have hu := hon u le_rfl
    rw [walkSlopes]
    change WalkSpec n t a i u (do
      tick 1
      pure (if v < 0 then [(u, v), (u + (L.toLine.eval u - P.toLine.eval u + 1) / -v, 0)]
        else [(u, v)]))
    rw [hdata hu.1]
    change WalkSpec n t a i u (do
      tick 1
      pure (if v < 0 then [(u, v), (d, 0)] else [(u, v)]))
    split_ifs with hneg
    · have hud : u < d := death_after_start (hlocal hu).2 hneg
      have h := stop_walk ht hi hb hud (hroot hu.1 (hon d hud.le).1 hneg)
        (fun s hs hd => hread hu hs (hon s hs) fun _ => hd)
      exact ⟨h.1, h.2, ⟨∅, rfl, by simp⟩⟩
    · refine ⟨fun s hs z => ?_, fun s hs z => ?_, ⟨∅, rfl, by simp⟩⟩
      · simp [readSlopes, not_le.mpr hs]
      · simp [readSlopes, hs, hread hu hs (hon s hs) fun h => (hneg h).elim]
  | @cons _ _ e es _ hnext hon hend hchange htail =>
    have hu := hon u le_rfl hnext
    rw [walkSlopes]
    change WalkSpec n t a i u (do
      tick 1
      if v < 0 ∧ u + (L.toLine.eval u - P.toLine.eval u + 1) / -v < e.1 then
        pure [(u, v), (u + (L.toLine.eval u - P.toLine.eval u + 1) / -v, 0)]
      else do
        let w ← walkSlopes HL L e.1 e.2 es
        pure ((u, v) :: w))
    rw [hdata hu.1]
    change WalkSpec n t a i u (do
      tick 1
      if v < 0 ∧ d < e.1 then pure [(u, v), (d, 0)]
      else do
        let w ← walkSlopes HL L e.1 e.2 es
        pure ((u, v) :: w))
    split_ifs with hstop
    · obtain ⟨hneg, hde⟩ := hstop
      have hud : u < d := death_after_start (hlocal hu).2 hneg
      have h := stop_walk ht hi hb hud (hroot hu.1 (hon d hud.le hde).1 hneg)
        (fun s hs hd => hread hu hs (hon s hs (hd.trans hde)) fun _ => hd)
      exact ⟨h.1, h.2, ⟨∅, rfl, by simp⟩⟩
    · have hdeneg : v < 0 → e.1 < d := by
        intro hneg
        refine lt_of_le_of_ne (le_of_not_gt (fun h => hstop ⟨hneg, h⟩)) (fun he => ?_)
        apply no_extinction_at_change ht hnd hi hb hnext hchange
        · rw [he]
          exact hroot hu.1 (he ▸ hend) hneg
        · intro s hs hse
          rw [relativeHeight_affine hu.1 (hon s hs.le hse).1 hv]
          exact positive_on_piece hs (hlocal hu).1 (hlocal hu).2 fun _ => hse.trans_eq he
      have hq : 0 < relativeHeight n t a i e.1 := by
        rw [relativeHeight_affine hu.1 hend hv]
        exact positive_on_piece hnext (hlocal hu).1 (hlocal hu).2 hdeneg
      have hh : 0 < height n t a i e.1 := by
        rwa [height_of_born ht hi (hb.trans hnext.le), max_eq_right hq.le]
      have hw := walk_spec ht hnd hi HL L hHL hL htail (hb.trans hnext.le) (Or.inr hq)
      refine ⟨fun s hs z => ?_, fun s hs z => ?_, ?_⟩
      · simp only [ret_bind, ret_pure, readSlopes, List.foldl_cons, ite_eq_right (not_le.mpr hs)]
        exact hw.before s (hs.trans hnext) z
      · change readSlopes s (walkSlopes HL L e.1 e.2 es).ret (if u ≤ s then v else z) = _
        rw [ite_eq_left hs]
        by_cases hse : s < e.1
        · rw [hw.before s hse v]
          exact (hread hu hs (hon s hs hse) fun h => hse.trans (hdeneg h)).symm
        · exact hw.correct s (le_of_not_gt hse) v
      · obtain ⟨F, htime, hF⟩ := hw.visits
        have hnot : e.1 ∉ F := fun h => (lt_irrefl _) (hF _ h).1
        refine ⟨insert e.1 F, ?_, fun r hr => ?_⟩
        · simp only [time_bind, time_pure, time_tick, Nat.add_zero, htime,
            Finset.card_insert_of_notMem hnot]
          omega
        · rcases Finset.mem_insert.mp hr with rfl | hr
          · exact ⟨hnext, hchange, hh⟩
          · obtain ⟨he, hc, hp⟩ := hF r hr
            exact ⟨hnext.trans he, hc, hp⟩
termination_by rest.length

private theorem birth_mono (ht : IsOrderedInput n t a) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    birth t i ≤ birth t j := by
  rcases hij.lt_or_eq with hij | rfl
  · by_cases h0 : i = 0
    · subst i
      simpa [birth] using birth_nonneg ht hj
    · simpa [birth, h0, show j ≠ 0 by omega] using (ht.2.1 i j (by omega) hij hj).le
  · exact le_rfl

private theorem start_eq_birth {i : ℕ} {L : HalfLine} (hL : L.toLine = line t a i) :
    L.start = birth t i := by
  change L.toLine.start = _
  rw [hL]
  cases i with
  | zero => rfl
  | succ i => simp [line_succ, birth]

private theorem slopesLoop_spec (ht : IsOrderedInput n t a) (hnd : ¬IsDegenerate n t a) {k : ℕ}
    (hk : ∀ i, 1 ≤ i → i ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ a i = m)
    (HL : Array HalfLine) (hHL : ∀ j ≤ n, (HL.getD j default).toLine = line t a j)
    {Ls : List HalfLine} {u : ℝ} {m : ℕ} {rest : List (ℝ × ℕ)}
    (hsched : Schedule n t a u m rest) {j : ℕ} (hlen : j + Ls.length = n + 1)
    (hbefore : j ≤ n → u ≤ birth t j)
    (hLs : ∀ i < Ls.length, (Ls.getD i default).toLine = line t a (j + i)) :
    let w := slopesLoop HL Ls (u, m) rest
    w.time ≤ (3 * k + 1) * Ls.length + rest.length ∧
      ∀ i < Ls.length, ∀ s, 0 ≤ s → slopeAt (w.ret.getD i []) s = slope n t a (j + i) s := by
  cases Ls with
  | nil => simp [slopesLoop]
  | cons L Ls =>
    have hj : j ≤ n := by simp only [List.length_cons] at hlen; omega
    have hL : L.toLine = line t a j := by simpa using hLs 0 (by simp)
    have hstart := start_eq_birth hL
    let p := advanceResidency L.start (u, m) rest
    obtain ⟨hp, hptr, hkeep, htrim⟩ := advance_spec hsched (hstart ▸ hbefore hj)
    have hw := walk_spec ht hnd hj HL L hHL hL htrim hstart.ge (Or.inl hstart)
    let w := walkSlopes HL L L.start p.ret.1.2 p.ret.2
    obtain ⟨F, htime, hF⟩ := hw.visits
    have hcard := card_kinks_le ht hk hj F (fun r hr => (hF r hr).2)
    have htail := slopesLoop_spec ht hnd hk HL hHL hkeep (j := j + 1) (Ls := Ls)
      (by simp only [List.length_cons] at hlen; omega)
      (fun h => hptr.trans (hstart.symm ▸ birth_mono ht (Nat.le_succ j) h)) (fun i hi => by
        have h := hLs (i + 1) (by simpa using hi)
        rw [show j + 1 + i = j + (i + 1) by omega]
        exact h)
    simp only [slopesLoop, time_bind, ret_bind, time_pure, ret_pure, Nat.add_zero]
    refine ⟨?_, fun i hi s hs => ?_⟩
    · have hcost : w.time ≤ 3 * k + 1 := by
        change w.time = 1 + F.card at htime
        omega
      change p.time + p.ret.2.length = rest.length at hp
      have htailCost : (slopesLoop HL Ls p.ret.1 p.ret.2).time ≤
          (3 * k + 1) * Ls.length + p.ret.2.length := htail.1
      change p.time + (w.time + (slopesLoop HL Ls p.ret.1 p.ret.2).time) ≤ _
      rw [List.length_cons, Nat.mul_succ]
      omega
    · cases i with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        rcases lt_or_ge s L.start with h | h
        · exact (hw.before s h 0).trans (slope_before_birth ht hs (h.trans_eq hstart)).symm
        · exact hw.correct s h 0
      | succ i =>
        rw [List.getD_cons_succ, show j + (i + 1) = j + 1 + i by omega]
        exact htail.2 i (by simpa using hi) s hs
termination_by Ls.length

private theorem residency_length_le {R : List (ℝ × ℕ)}
    (hindex : ∀ e ∈ R, e.2 ≤ n)
    (hsteep : R.Pairwise fun e f => (line t a e.2).b < (line t a f.2).b) :
    R.length ≤ n + 1 := by
  have hn : (R.map Prod.snd).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hsteep.imp (fun h he => by simp [he] at h)
  have hsub : (R.map Prod.snd).toFinset ⊆ Finset.range (n + 1) := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hindex e he))
  simpa [List.toFinset_card_of_nodup hn] using Finset.card_le_card hsub

/-- **Slope functions of interacting trajectories at declared cost at most $C (k + 1)(n + 1)$.**
There is a constant $C$ such that, for every $k$ and every ordered non-degenerate list $\beta$ of
$n$ births whose initial slopes are integers in $\{1, \ldots, k\}$: computing all slope functions
has declared cost at most $C (k + 1)(n + 1)$ under its cost model (one unit per birth, per forward
move and per removed residency of the residency computation, and per pointer move and per visited
residency of the slope walks); and for every $i \le n$ and $s \ge 0$, the slope that the $i$-th
breakpoint list records at $s$ is the right slope $v_i(s)$.

The source does not prove the cost or the correctness of this walk; the algorithm of its Section 5.2
works differently.

Source's version: Corollary 3.4 states that, for any finite, nondegenerate, ordered input of size
$n$ with every initial slope in $\{1, \ldots, k\}$, the slope functions can be computed by a
deterministic algorithm of runtime $O(kn)$.

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Corollary 3.4 and its proof (Section 4.3); numbering of
arXiv:2502.11561v4 (the version read). -/
public theorem allSlopes_time_correct :
    ∃ C : ℕ, ∀ (k : ℕ) (β : List (ℝ × ℝ)), IsOrderedInput β.length (inT β) (inA β) →
      ¬IsDegenerate β.length (inT β) (inA β) →
      (∀ i, 1 ≤ i → i ≤ β.length → ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ inA β i = m) →
      (allSlopes β).time ≤ C * (k + 1) * (β.length + 1) ∧
        ∀ i ≤ β.length, ∀ s, 0 ≤ s →
          slopeAt ((allSlopes β).ret.getD i []) s = slope β.length (inT β) (inA β) i s
    := by
  refine ⟨5, fun k β ht hnd hk => ?_⟩
  obtain ⟨_, hI⟩ := residencyLoop_inv β ht β.length 0 _ _ 0 (by omega) (loopInv_init β)
  simp only [List.drop_zero] at hI
  let r := (residencies β).ret
  have hshape : _ := hI.shape
  have hhead : r.1.toList.head? = some (0, 0) := hshape.head
  obtain ⟨rest, hrest⟩ : ∃ rest, r.1.toList = (0, 0) :: rest := by
    cases h : r.1.toList with
    | nil => simp [h] at hhead
    | cons e es => exact ⟨es, by simpa [h] using hhead⟩
  have hlookup (s : ℝ) (hs : 0 ≤ s) :
      rest.foldl (fun j e => if e.1 ≤ s then e.2 else j) 0 =
        topIndex (line (inT β) (inA β)) β.length s := by
    have h : topIndex (line (inT β) (inA β)) β.length s = residencyAt r.1.toList s :=
      hI.lookup s hs
    simpa [residencyAt, hrest] using h.symm
  have hsorted := hshape.sorted
  have hsteep := hshape.slopes
  have htop := hshape.on_env
  change r.1.toList.Pairwise _ at hsorted hsteep
  change ∀ e ∈ r.1.toList, e.2 ≤ β.length ∧ _ at htop
  have hrlen := residency_length_le (fun e he => (htop e he).1) hsteep
  rw [hrest, List.length_cons] at hrlen
  rw [hrest] at hsorted hsteep htop
  have hsched := schedule_of_lookup (cur := (0, 0)) ht hnd le_rfl (Or.inl rfl)
    (fun e he => mem_tops.2 (htop e he)) hsorted hsteep hlookup
  have hLsize : r.2.toList.length = β.length + 1 := by
    rw [Array.length_toList]
    exact hI.hl_size
  have hHL : ∀ m ≤ β.length, (r.2.getD m default).toLine = line (inT β) (inA β) m :=
    hI.hl_line
  have hw := slopesLoop_spec ht hnd hk r.2 hHL hsched (j := 0) (Ls := r.2.toList)
    (by simpa only [Nat.zero_add] using hLsize) (fun _ => le_rfl) (fun i hi => by
      rw [array_toList_getD, Nat.zero_add]
      exact hHL i (by omega))
  have hres := residencies_time_le β
  have hret : (allSlopes β).ret = (slopesLoop r.2 r.2.toList (0, 0) rest).ret := by
    simp only [allSlopes, ret_bind]
    change (match r.1.toList with
      | [] => pure []
      | cur :: rest => slopesLoop r.2 r.2.toList cur rest).ret = _
    rw [hrest]
  refine ⟨?_, fun i hi s hs => ?_⟩
  · simp only [allSlopes, time_bind]
    change (residencies β).time + (match r.1.toList with
      | [] => pure []
      | cur :: rest => slopesLoop r.2 r.2.toList cur rest).time ≤ _
    rw [hrest]
    change (residencies β).time + (slopesLoop r.2 r.2.toList (0, 0) rest).time ≤ _
    have hcost := hw.1
    change (slopesLoop r.2 r.2.toList (0, 0) rest).time ≤ _ at hcost
    rw [hLsize] at hcost
    have hmul : (3 * k + 5) * (β.length + 1) ≤ 5 * (k + 1) * (β.length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    apply le_trans _ hmul
    rw [show 3 * k + 5 = (3 * k + 1) + 4 by omega, Nat.add_mul]
    omega
  · rw [hret]
    have hcorrect := hw.2 i (by omega) s hs
    simpa only [Nat.zero_add] using hcorrect

end WantedExt.Biology.PoissonianInteractingTrajectoriesWanted
