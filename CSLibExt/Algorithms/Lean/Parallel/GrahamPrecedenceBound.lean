/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Parallel.PrecedenceScheduling
import Mathlib.Tactic

/-!
# Graham's bound for list scheduling with precedence constraints

A greedy schedule of jobs with precedence constraints on $m$ identical machines has makespan $C$
with $m C \le \sum_j p_j + (m - 1)\,\mathrm{span}$, so it is within a factor $2 - 1/m$ of every
schedule; and greedy schedules exist.

## Main results

* `PrecedenceSchedule.greedy_makespan_bound`: Graham's bound for greedy schedules, the ratio
  $2 - 1/m$, and the existence of greedy schedules.

## Implementation notes

* Graham's chain: walking back from the job that finishes last, through the predecessor that
  finishes last, gives a chain of jobs that runs in every slot before the makespan that is not
  full (`exists_chain_cover`).
* For unit-time jobs on Brent's DAG model, `Brent.Schedule.greedy_length_le` is the same bound,
  `p * T ≤ n + (p - 1) * span`, for its greedy schedules.
* A greedy schedule is built slot by slot from one that runs one job at a time in a topological
  order. If a job `j` is ready at a slot `t` while a machine is free, it starts at `t`, and every
  job that started after `t` starts `p j` slots later; this keeps the schedule feasible, changes
  nothing before `t` and adds one job at `t`. Once no slot below `∑ j, p j + 1` lets a ready job
  wait, every job has started by then, so the schedule is greedy.

## References

* R. L. Graham, *Bounds for certain multiprocessing anomalies*, Bell System Technical Journal
  45(9) (1966), 1563–1581, the version read.
* R. L. Graham, *Bounds on multiprocessing timing anomalies*, SIAM Journal on Applied
  Mathematics 17(2) (1969), 416–429, the version read.
* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press (2011), electronic edition, Exercise 2.3, the version read.
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.Parallel

variable {J : Type*} [Fintype J] {G : Digraph J} {p : J → ℕ} {m : ℕ}

-- The loads of the slots below `T` count, for each job, its slots below `T`.
private theorem sum_slotLoad_range (s : J → ℕ) (T : ℕ) :
    ∑ u ∈ range T, slotLoad p s u =
      ∑ j, ((range T).filter fun u => s j ≤ u ∧ u < s j + p j).card := by
  simp only [slotLoad, card_eq_sum_ones, sum_filter]
  exact sum_comm

-- The loads of the slots below any `T` add up to at most the total work.
private theorem sum_slotLoad_range_le (s : J → ℕ) (T : ℕ) :
    ∑ u ∈ range T, slotLoad p s u ≤ ∑ j, p j := by
  rw [sum_slotLoad_range]
  refine sum_le_sum fun j _ => ?_
  calc ((range T).filter fun u => s j ≤ u ∧ u < s j + p j).card
      ≤ (Ico (s j) (s j + p j)).card := card_le_card fun u hu => by
        simp only [mem_filter, mem_range] at hu
        exact mem_Ico.mpr hu.2
    _ = p j := by simp

-- When every job finishes by `T`, the loads of the slots below `T` add up to the total work.
private theorem sum_slotLoad_range_eq (s : J → ℕ) {T : ℕ} (hT : ∀ j, s j + p j ≤ T) :
    ∑ u ∈ range T, slotLoad p s u = ∑ j, p j := by
  rw [sum_slotLoad_range]
  refine sum_congr rfl fun j _ => ?_
  have h : ((range T).filter fun u => s j ≤ u ∧ u < s j + p j) = Ico (s j) (s j + p j) := by
    ext u
    simp only [mem_filter, mem_range, mem_Ico]
    exact ⟨fun h => h.2, fun h => ⟨by have := hT j; omega, h⟩⟩
  rw [h]
  simp

-- Every job finishes by the makespan.
private theorem start_add_le_sup (s : J → ℕ) (j : J) : s j + p j ≤ univ.sup fun k => s k + p k :=
  le_sup (f := fun k => s k + p k) (mem_univ j)

-- A job finishes before every job it reaches starts.
private theorem start_add_le_of_transGen (S : PrecedenceSchedule G p m) {a b : J}
    (h : Relation.TransGen G.Adj a b) : S.start a + p a ≤ S.start b := by
  induction h with
  | single hab => exact S.precedence hab
  | tail _ hbc ih => exact ih.trans ((Nat.le_add_right _ _).trans (S.precedence hbc))

-- Every schedule takes at least the total work divided by the number of machines.
private theorem sum_le_mul_makespan (S : PrecedenceSchedule G p m) :
    ∑ j, p j ≤ m * univ.sup fun j => S.start j + p j := by
  rw [← sum_slotLoad_range_eq S.start (start_add_le_sup S.start)]
  calc ∑ u ∈ range (univ.sup fun j => S.start j + p j), slotLoad p S.start u
      ≤ ∑ _u ∈ range (univ.sup fun j => S.start j + p j), m := sum_le_sum fun u _ => S.capacity u
    _ = m * univ.sup fun j => S.start j + p j := by simp [mul_comm]

-- Every schedule takes at least the span.
private theorem span_le_makespan (S : PrecedenceSchedule G p m) :
    PrecedenceSchedule.span G p ≤ univ.sup fun j => S.start j + p j := by
  classical
  rw [PrecedenceSchedule.span_le_iff]
  intro c hc
  have hdisj : (c : Set J).PairwiseDisjoint fun k => Ico (S.start k) (S.start k + p k) := by
    intro a ha b hb hab
    change Disjoint (Ico (S.start a) (S.start a + p a)) (Ico (S.start b) (S.start b + p b))
    rw [disjoint_left]
    intro u hu hu'
    rw [mem_Ico] at hu hu'
    rcases hc ha hb hab with h | h
    · have := start_add_le_of_transGen S h
      omega
    · have := start_add_le_of_transGen S h
      omega
  calc ∑ k ∈ c, p k = (c.biUnion fun k => Ico (S.start k) (S.start k + p k)).card := by
        rw [card_biUnion hdisj]
        simp
    _ ≤ (range (univ.sup fun j => S.start j + p j)).card := card_le_card fun u hu => by
        obtain ⟨k, -, hk⟩ := mem_biUnion.mp hu
        rw [mem_Ico] at hk
        have := start_add_le_sup (p := p) S.start k
        rw [mem_range]
        omega
    _ = univ.sup fun j => S.start j + p j := card_range _

-- Graham's chain: for a greedy schedule and a job `j`, a chain of jobs, each `j` or a job that
-- reaches `j`, runs in every slot that is not full before `j` finishes.
private theorem exists_chain_cover {S : PrecedenceSchedule G p m} (hS : S.Greedy) (j : J) :
    ∃ c : Finset J, IsChain (Relation.TransGen G.Adj) (c : Set J) ∧
      (∀ k ∈ c, k = j ∨ Relation.TransGen G.Adj k j) ∧
      ∀ u < S.start j + p j, slotLoad p S.start u < m →
        ∃ k ∈ c, S.start k ≤ u ∧ u < S.start k + p k := by
  classical
  induction j using (Digraph.isAcyclic_iff_wellFounded.mp S.acyclic).induction with
  | h j ih =>
    by_cases hpred : ∃ i, G.Adj i j
    · have hne : (univ.filter fun i => G.Adj i j).Nonempty := by
        obtain ⟨i, hi⟩ := hpred
        exact ⟨i, by simpa using hi⟩
      obtain ⟨i, hi, hmax⟩ := exists_max_image _ (fun i => S.start i + p i) hne
      simp only [mem_filter, mem_univ, true_and] at hi hmax
      obtain ⟨c, hc, hanc, hcov⟩ := ih i hi
      have hreach : ∀ k ∈ c, Relation.TransGen G.Adj k j := fun k hk => by
        rcases hanc k hk with rfl | h
        · exact Relation.TransGen.single hi
        · exact h.tail hi
      refine ⟨insert j c, ?_, ?_, ?_⟩
      · rw [coe_insert]
        exact hc.insert fun b hb _ => Or.inr (hreach b (mem_coe.mp hb))
      · intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact Or.inl rfl
        · exact Or.inr (hreach k hk)
      · intro u hu hlt
        by_cases hui : u < S.start i + p i
        · obtain ⟨k, hk, hk'⟩ := hcov u hui hlt
          exact ⟨k, mem_insert_of_mem hk, hk'⟩
        · by_cases huj : u < S.start j
          · exact absurd (hS u j huj fun i' hi' => (hmax i' hi').trans (not_lt.mp hui)) hlt.ne
          · exact ⟨j, mem_insert_self j c, not_lt.mp huj, hu⟩
    · refine ⟨{j}, ?_, fun k hk => Or.inl (mem_singleton.mp hk), fun u hu hlt => ?_⟩
      · rw [coe_singleton]
        exact Set.subsingleton_singleton.isChain
      · by_cases huj : u < S.start j
        · exact absurd (hS u j huj fun i hi => absurd ⟨i, hi⟩ hpred) hlt.ne
        · exact ⟨j, mem_singleton_self j, not_lt.mp huj, hu⟩

-- Graham's bound: a greedy schedule has `m * C ≤ ∑ j, p j + (m - 1) * span`.
private theorem mul_makespan_le_of_greedy {S : PrecedenceSchedule G p m} (hS : S.Greedy) :
    m * (univ.sup fun j => S.start j + p j) ≤
      ∑ j, p j + (m - 1) * PrecedenceSchedule.span G p := by
  classical
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp [univ_eq_empty]
  obtain ⟨j₁, -, hj₁⟩ := exists_mem_eq_sup univ univ_nonempty fun j => S.start j + p j
  obtain ⟨c, hc, -, hcov⟩ := exists_chain_cover hS j₁
  set C := univ.sup fun j => S.start j + p j with hC
  set F := (range C).filter fun u => ¬ slotLoad p S.start u < m with hF
  set N := (range C).filter fun u => slotLoad p S.start u < m with hN
  have hFN : N.card + F.card = C := by
    rw [hF, hN, card_filter_add_card_filter_not, card_range]
  -- The slots that are not full are covered by the chain, so there are at most `span` of them.
  have hcovN : ∀ u ∈ N, ∃ k ∈ c, S.start k ≤ u ∧ u < S.start k + p k := fun u hu => by
    rw [hN, mem_filter, mem_range] at hu
    exact hcov u (hj₁ ▸ hu.1) hu.2
  have hNspan : N.card ≤ PrecedenceSchedule.span G p :=
    calc N.card ≤ (c.biUnion fun k => Ico (S.start k) (S.start k + p k)).card :=
          card_le_card fun u hu => by
            obtain ⟨k, hk, hk'⟩ := hcovN u hu
            exact mem_biUnion.mpr ⟨k, hk, mem_Ico.mpr hk'⟩
      _ ≤ ∑ k ∈ c, (Ico (S.start k) (S.start k + p k)).card := card_biUnion_le
      _ = ∑ k ∈ c, p k := by simp
      _ ≤ PrecedenceSchedule.span G p := (PrecedenceSchedule.span_le_iff G p _).mp le_rfl c hc
  -- The full slots carry `m` jobs each and the others at least one.
  have hwork : m * F.card + N.card ≤ ∑ j, p j := by
    rw [← sum_slotLoad_range_eq S.start (start_add_le_sup S.start),
      ← sum_filter_add_sum_filter_not (range C) fun u => ¬ slotLoad p S.start u < m]
    have hfull : ∀ u ∈ F, slotLoad p S.start u = m := fun u hu => by
      rw [hF, mem_filter] at hu
      have := S.capacity u
      omega
    have hbusy : ∀ u ∈ N, 1 ≤ slotLoad p S.start u := fun u hu => by
      obtain ⟨k, -, hk⟩ := hcovN u hu
      exact card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩
    have h₁ : ∑ u ∈ F, slotLoad p S.start u = m * F.card := by
      rw [sum_congr rfl hfull, sum_const, smul_eq_mul, mul_comm]
    have h₂ : N.card ≤ ∑ u ∈ N, slotLoad p S.start u := by
      rw [card_eq_sum_ones]
      exact sum_le_sum hbusy
    have hN' : ((range C).filter fun u => ¬ ¬ slotLoad p S.start u < m) = N := by
      rw [hN]
      exact filter_congr fun u _ => not_not
    rw [hN', ← hF]
    omega
  have hm := S.machines_pos
  have hsplit : m * N.card = N.card + (m - 1) * N.card := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [add_tsub_cancel_right]
    ring
  have hspan := Nat.mul_le_mul_left (m - 1) hNspan
  calc m * C = m * F.card + m * N.card := by rw [← hFN, mul_add, add_comm]
    _ ≤ ∑ j, p j + (m - 1) * PrecedenceSchedule.span G p := by omega

-- So a greedy schedule is within a factor `2 - 1 / m` of every schedule.
private theorem mul_makespan_le_two_mul_sub_one {S : PrecedenceSchedule G p m} (hS : S.Greedy)
    (S' : PrecedenceSchedule G p m) :
    m * (univ.sup fun j => S.start j + p j) ≤
      (2 * m - 1) * univ.sup fun j => S'.start j + p j := by
  have h₁ := mul_makespan_le_of_greedy hS
  have h₂ := sum_le_mul_makespan S'
  have h₃ := Nat.mul_le_mul_left (m - 1) (span_le_makespan S')
  have hm := S.machines_pos
  rw [show 2 * m - 1 = m + (m - 1) by omega, add_mul]
  omega

-- A schedule that lets no ready job wait while a machine is free, at the slots below `T`.
private def GreedyBelow (S : PrecedenceSchedule G p m) (T : ℕ) : Prop :=
  ∀ t < T, ∀ j, t < S.start j → (∀ i, G.Adj i j → S.start i + p i ≤ t) →
    slotLoad p S.start t = m

-- A schedule exists: run the jobs one at a time, in a topological order.
private theorem nonempty_precedenceSchedule (hp : ∀ j, 0 < p j) (hm : 0 < m)
    (hG : G.IsAcyclic) : Nonempty (PrecedenceSchedule G p m) := by
  classical
  obtain ⟨σ, hσ⟩ := hG.exists_isTopologicalOrder
  set P := ∑ j, p j
  have hpP : ∀ j, p j ≤ P := fun j => single_le_sum (f := p) (fun _ _ => Nat.zero_le _)
    (mem_univ j)
  -- Each job runs within `[P * σ j, P * (σ j + 1))`.
  have hrun : ∀ j u, P * (σ j : ℕ) ≤ u → u < P * (σ j : ℕ) + p j → u < P * ((σ j : ℕ) + 1) :=
    fun j u _ hu => by
      have := hpP j
      rw [mul_add, mul_one]
      omega
  refine ⟨{ start := fun j => P * (σ j : ℕ)
            duration_pos := hp
            machines_pos := hm
            acyclic := hG
            precedence := fun a b hab => ?_
            capacity := fun u => ?_ }⟩
  · have hlt : (σ a : ℕ) + 1 ≤ σ b := hσ hab
    have h₁ := Nat.mul_le_mul_left P hlt
    have h₂ := hpP a
    rw [mul_add, mul_one] at h₁
    change P * (σ a : ℕ) + p a ≤ P * (σ b : ℕ)
    omega
  · refine (card_le_one.mpr fun a ha b hb => ?_).trans hm
    rw [mem_filter] at ha hb
    dsimp only at ha hb
    have hab : (σ a : ℕ) = σ b := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := Nat.mul_le_mul_left P (show (σ a : ℕ) + 1 ≤ σ b by omega)
        have := hrun a u ha.2.1 ha.2.2
        omega
      · have := Nat.mul_le_mul_left P (show (σ b : ℕ) + 1 ≤ σ a by omega)
        have := hrun b u hb.2.1 hb.2.2
        omega
    exact σ.injective (Fin.ext hab)

-- If a job `j` is ready at the slot `t` but starts later while a machine is free at `t`, start it
-- at `t` and delay every job that started after `t` by `p j`: the schedule stays feasible, lets no
-- job wait below `t` and runs one more job at `t`.
private theorem exists_shift {S : PrecedenceSchedule G p m} {t : ℕ} (hS : GreedyBelow S t)
    {j : J} (hj : t < S.start j) (hready : ∀ i, G.Adj i j → S.start i + p i ≤ t)
    (hfree : slotLoad p S.start t < m) :
    ∃ S' : PrecedenceSchedule G p m, GreedyBelow S' t ∧
      slotLoad p S'.start t = slotLoad p S.start t + 1 := by
  classical
  set s := S.start with hs
  let s' : J → ℕ := fun k => if k = j then t else if s k ≤ t then s k else s k + p j
  have hs'j : s' j = t := by simp [s']
  have hs'le : ∀ k, s k ≤ t → s' k = s k := fun k hk => by
    have hkj : k ≠ j := fun h => by
      subst h
      omega
    simp [s', hkj, hk]
  have hs'gt : ∀ k, k ≠ j → t < s k → s' k = s k + p j := fun k hk hkt => by
    simp [s', hk, not_le.mpr hkt]
  have hpj := S.duration_pos j
  -- Below `t` nothing changes.
  have hload_lt : ∀ u < t, slotLoad p s' u = slotLoad p s u := fun u hu => by
    unfold slotLoad
    congr 1
    refine filter_congr fun k _ => ?_
    by_cases hkj : k = j
    · subst hkj
      rw [hs'j]
      omega
    · by_cases hkt : s k ≤ t
      · rw [hs'le k hkt]
      · rw [hs'gt k hkj (not_le.mp hkt)]
        omega
  -- At `t`, the job `j` joins the jobs that run there.
  have hload_t : slotLoad p s' t = slotLoad p s t + 1 := by
    unfold slotLoad
    have hfilter : (univ.filter fun k => s' k ≤ t ∧ t < s' k + p k) =
        insert j (univ.filter fun k => s k ≤ t ∧ t < s k + p k) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hkj : k = j
      · subst hkj
        rw [hs'j]
        have := S.duration_pos k
        constructor
        · exact fun _ => Or.inl rfl
        · exact fun _ => ⟨le_rfl, by omega⟩
      · by_cases hkt : s k ≤ t
        · rw [hs'le k hkt]
          exact ⟨fun h => Or.inr h, fun h => h.resolve_left hkj⟩
        · rw [hs'gt k hkj (not_le.mp hkt)]
          constructor
          · intro h
            omega
          · rintro (h | h)
            · exact absurd h hkj
            · omega
    rw [hfilter, card_insert_of_notMem]
    simp only [mem_filter, mem_univ, true_and, not_and, not_lt]
    intro h
    omega
  -- After `t` and before `j` finishes, only `j` and jobs running at `t` run.
  have hload_mid : ∀ u, t < u → u < t + p j → slotLoad p s' u ≤ slotLoad p s t + 1 :=
    fun u htu hu => by
      unfold slotLoad
      calc (univ.filter fun k => s' k ≤ u ∧ u < s' k + p k).card
          ≤ (insert j (univ.filter fun k => s k ≤ t ∧ t < s k + p k)).card :=
            card_le_card fun k hk => by
              simp only [mem_filter, mem_univ, true_and] at hk
              simp only [mem_insert, mem_filter, mem_univ, true_and]
              by_cases hkj : k = j
              · exact Or.inl hkj
              · right
                by_cases hkt : s k ≤ t
                · rw [hs'le k hkt] at hk
                  exact ⟨hkt, by omega⟩
                · rw [hs'gt k hkj (not_le.mp hkt)] at hk
                  omega
        _ ≤ (univ.filter fun k => s k ≤ t ∧ t < s k + p k).card + 1 := card_insert_le _ _
  -- From the finish of `j` on, the jobs run as they ran `p j` slots earlier.
  have hload_late : ∀ u, t + p j ≤ u → slotLoad p s' u ≤ slotLoad p s (u - p j) :=
    fun u hu => by
      unfold slotLoad
      refine card_le_card fun k hk => ?_
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      by_cases hkj : k = j
      · subst hkj
        rw [hs'j] at hk
        omega
      · by_cases hkt : s k ≤ t
        · rw [hs'le k hkt] at hk
          omega
        · rw [hs'gt k hkj (not_le.mp hkt)] at hk
          omega
  have hprec : Cslib.Scheduling.ProjectNetwork.IsPrecedenceFeasible G p s' := by
    intro a b hab
    have hsab : s a + p a ≤ s b := S.precedence hab
    have hpa := S.duration_pos a
    by_cases hb : b = j
    · subst hb
      have := hready a hab
      rw [hs'le a (by omega), hs'j]
      exact this
    · by_cases ha : a = j
      · subst ha
        rw [hs'j, hs'gt b hb (by omega)]
        omega
      · by_cases hat : s a ≤ t
        · rw [hs'le a hat]
          by_cases hbt : s b ≤ t
          · rw [hs'le b hbt]
            exact hsab
          · rw [hs'gt b hb (not_le.mp hbt)]
            omega
        · rw [hs'gt a ha (not_le.mp hat), hs'gt b hb (by omega)]
          omega
  have hcap : ∀ u, slotLoad p s' u ≤ m := by
    intro u
    rcases lt_trichotomy u t with hu | rfl | hu
    · rw [hload_lt u hu]
      exact S.capacity u
    · rw [hload_t]
      omega
    · by_cases hu' : u < t + p j
      · exact (hload_mid u hu hu').trans hfree
      · exact (hload_late u (not_lt.mp hu')).trans (S.capacity _)
  refine ⟨{ start := s'
            duration_pos := S.duration_pos
            machines_pos := S.machines_pos
            acyclic := S.acyclic
            precedence := hprec
            capacity := hcap }, ?_, hload_t⟩
  intro u hu k hk hpre
  change u < s' k at hk
  change ∀ i, G.Adj i k → s' i + p i ≤ u at hpre
  change slotLoad p s' u = m
  rw [hload_lt u hu]
  refine hS u hu k ?_ fun i hi => ?_
  · change u < s k
    by_cases hkj : k = j
    · subst hkj
      omega
    · by_cases hkt : s k ≤ t
      · rw [hs'le k hkt] at hk
        exact hk
      · omega
  · change s i + p i ≤ u
    have hi' := hpre i hi
    by_cases hij : i = j
    · subst hij
      rw [hs'j] at hi'
      omega
    · by_cases hit : s i ≤ t
      · rw [hs'le i hit] at hi'
        exact hi'
      · rw [hs'gt i hij (not_le.mp hit)] at hi'
        omega

-- A schedule that lets no job wait below `t` can be made to let none wait at `t` either.
private theorem exists_greedyBelow_succ {S : PrecedenceSchedule G p m} {t : ℕ}
    (hS : GreedyBelow S t) : ∃ S' : PrecedenceSchedule G p m, GreedyBelow S' (t + 1) := by
  suffices h : ∀ n, ∀ S : PrecedenceSchedule G p m, GreedyBelow S t →
      m - slotLoad p S.start t = n → ∃ S' : PrecedenceSchedule G p m, GreedyBelow S' (t + 1) from
    h _ S hS rfl
  intro n
  induction n with
  | zero =>
    intro S hS hn
    refine ⟨S, fun u hu k hk hpre => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
    · exact hS u hu k hk hpre
    · have := S.capacity u
      omega
  | succ n ih =>
    intro S hS hn
    by_cases hg : ∀ k, t < S.start k → (∀ i, G.Adj i k → S.start i + p i ≤ t) →
        slotLoad p S.start t = m
    · refine ⟨S, fun u hu k hk hpre => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
      · exact hS u hu k hk hpre
      · exact hg k hk hpre
    · push Not at hg
      obtain ⟨k, hk, hpre, hne⟩ := hg
      have hfree : slotLoad p S.start t < m := lt_of_le_of_ne (S.capacity t) hne
      obtain ⟨S', hS', hload⟩ := exists_shift hS hk hpre hfree
      exact ih S' hS' (by omega)

-- Schedules that let no job wait below any given slot exist.
private theorem exists_greedyBelow (hp : ∀ j, 0 < p j) (hm : 0 < m) (hG : G.IsAcyclic) (T : ℕ) :
    ∃ S : PrecedenceSchedule G p m, GreedyBelow S T := by
  induction T with
  | zero =>
    obtain ⟨S⟩ := nonempty_precedenceSchedule hp hm hG
    exact ⟨S, fun u hu => absurd hu (Nat.not_lt_zero u)⟩
  | succ T ih =>
    obtain ⟨S, hS⟩ := ih
    exact exists_greedyBelow_succ hS

-- A schedule that lets no job wait below `∑ j, p j + 1` is greedy: every slot below that and
-- before the last start is busy, so every job starts before it.
private theorem greedy_of_greedyBelow {S : PrecedenceSchedule G p m}
    (hS : GreedyBelow S (∑ j, p j + 1)) : S.Greedy := by
  classical
  have hbusy : ∀ u < ∑ j, p j + 1, (∃ k, u < S.start k) → 0 < slotLoad p S.start u := by
    rintro u hu ⟨k, hk⟩
    by_contra h0
    have h0' : slotLoad p S.start u = 0 := by omega
    rw [slotLoad_eq_zero_iff] at h0'
    obtain ⟨j, hj, hmin⟩ := (Digraph.isAcyclic_iff_wellFounded.mp S.acyclic).has_min
      {k | u < S.start k} ⟨k, hk⟩
    have := hS u hu j hj fun i hi => h0' i (not_lt.mp fun h => hmin i h hi)
    have := S.machines_pos
    omega
  have hlast : ∀ k, S.start k < ∑ j, p j + 1 := by
    intro k
    by_contra hk
    push Not at hk
    have h₁ : ∑ j, p j + 1 ≤ ∑ u ∈ range (∑ j, p j + 1), slotLoad p S.start u :=
      calc ∑ j, p j + 1 = ∑ _u ∈ range (∑ j, p j + 1), 1 := by simp
        _ ≤ ∑ u ∈ range (∑ j, p j + 1), slotLoad p S.start u :=
          sum_le_sum fun u hu => hbusy u (mem_range.mp hu) ⟨k, (mem_range.mp hu).trans_le hk⟩
    have h₂ := sum_slotLoad_range_le (p := p) S.start (∑ j, p j + 1)
    omega
  exact fun u k hk hpre => hS u (hk.trans (hlast k)) k hk hpre

/-- **Graham's bound for list scheduling with precedence constraints.** Let $J$ be a finite set of
jobs with processing times $p_j \in \mathbb{N}$, let $\prec$ be precedence constraints given by a
directed graph on $J$, and let $m$ be a number of identical machines. A schedule gives each job
$j$ a start slot $s_j \in \mathbb{N}$, and $j$ then runs in the slots $t$ with
$s_j \le t < s_j + p_j$. It requires $p_j \ge 1$ for every job, $m \ge 1$, constraints with no
directed cycle, $s_i + p_i \le s_j$ whenever $i \prec j$, and at most $m$ jobs in each slot. It is
greedy if, at every slot $t$, whenever some job $j$ with $t < s_j$ has all its predecessors
finished by $t$, all $m$ machines are busy in slot $t$. Its makespan $C$ is the latest finish
$\max_j (s_j + p_j)$, and $0$ when there are no jobs. The span is the largest total processing
time $\sum_{j \in c} p_j$ of a chain $c$, a set of jobs any two of which are joined by a directed
path.

Then every greedy schedule has a makespan $C$ with
$m C \le \sum_{j \in J} p_j + (m - 1)\,\mathrm{span}$, and $m C \le (2m - 1)\,C'$ for the makespan
$C'$ of every schedule; that is, $C \le (2 - 1/m)\,C^*$ for the optimal makespan $C^*$. Moreover,
when $p_j \ge 1$ for every job, $m \ge 1$ and the constraints have no directed cycle, a greedy
schedule exists.

Source: R. L. Graham, *Bounds on multiprocessing timing anomalies*, SIAM Journal on Applied
Mathematics 17(2) (1969), Section 3, Theorem 1 and its proof, (1)–(6) (pp. 419–420), and *Bounds for
certain multiprocessing anomalies*, Bell System Technical Journal 45(9) (1966), the Theorem and its
proof, (7)–(10) (pp. 1570–1571), both in the copies on the author's page (the versions read), which
are stated there for task times in $[0, \infty)$ (1966) or $(0, \infty)$ (1969), a partial order and
schedules produced from priority lists, comparing two executions on $n$ and $n'$ processors; with
the same tasks, order and number $m$ of processors, (2) and (5) of the 1969 paper give
$m C \le \sum_j p_j + (m - 1) \sum_{j \in c} p_j$ for a chain $c$, and (6) the ratio $2 - 1/m$
between two list executions. They are stated here for schedules in unit slots, and for every greedy
schedule, which is the property of those schedules the proofs use, compared with every schedule, not
only list schedules: the bounds (4) of the 1969 paper and (9)–(10) of the 1966 paper that the proofs
use for the other execution hold for every schedule. So the ratio $2 - 1/m$ against the optimal
makespan is derived here, as is the existence of greedy schedules. D. P. Williamson and D. B.
Shmoys, *The Design of Approximation Algorithms* (2011), electronic edition, Exercise 2.3 (p. 59),
asks for the factor $2$. -/
theorem PrecedenceSchedule.greedy_makespan_bound (G : Digraph J) (p : J → ℕ) (m : ℕ) :
    (∀ S : PrecedenceSchedule G p m, S.Greedy →
      m * (univ.sup fun j => S.start j + p j) ≤
          ∑ j, p j + (m - 1) * PrecedenceSchedule.span G p ∧
        ∀ S' : PrecedenceSchedule G p m,
          m * (univ.sup fun j => S.start j + p j) ≤
            (2 * m - 1) * univ.sup fun j => S'.start j + p j) ∧
    ((∀ j, 0 < p j) → 0 < m → G.IsAcyclic → ∃ S : PrecedenceSchedule G p m, S.Greedy) := by
  refine ⟨fun S hS => ⟨mul_makespan_le_of_greedy hS, mul_makespan_le_two_mul_sub_one hS⟩,
    fun hp hm hG => ?_⟩
  obtain ⟨S, hS⟩ := exists_greedyBelow hp hm hG (∑ j, p j + 1)
  exact ⟨S, greedy_of_greedyBelow hS⟩

end Cslib.Algorithms.Lean.Parallel
